// hgtb2.rs : height program B2 for Erdos #307, level |U| = 61.  Same mathematics and the same final tests as
// hgtb_final.rs (program B); only the join is new.  Independent of l61v3.rs.
//
// U = W + {u,v}, |W| = 59, u<v the two largest primes.  (M) S(U) > 2; (L) with r(p) in F_2^128 (bit c = [p is a
// non-residue mod the c-th prime, c = 1 is 3]) the vectors of U sum to zero on the coordinates of U;
// (P) every prime <= 73 is in U (F73); (P173) every prime <= 173 is in U (F173); (law4) n1(W)+e = 2 mod 4.
// Mass is tested with floor(2^100/p), slack 64 units in the direction that keeps a set.
//
// Join: key(p) = r(p) on coordinates 1..nk (nk = 20 for F73, 39 for F173); necessary: key(u)^key(v) = kappa(W).
// New in B2 (no new mathematical filter; every pair with key(u)^key(v) = kappa(W) is still produced and counted):
//  (1) the primes of one class mod 4 and one key shard (the low ks key bits) are stored in a bucket table (see Tab);
//  (2) per W the pass is a NEON compare of 16-bit fingerprints, 2 buckets per vector, all 4x4 lane pairs;
//  (3) the supercritical W are collected first and processed grouped by the top bits of kappa, so that a pair of
//      table chunks stays in cache for all W of the group;
//  (4) key sharding: only two shards are resident; W with shard bits ks(kappa) = c ^ c' is joined on (c, c').
//  (5) narrow W (u bounded by mass, short range): one table lookup per (W,u), as in B, without a per-block loop.
use std::env;
use std::time::Instant;

const SB: u32 = 100;
const SLACK: u128 = 64;
const PRE: usize = 2000;
const TARGET: usize = 59;

#[derive(Clone)]
struct Q { q: u32, m: u64, qr: [u64; 12] }
impl Q {
    #[inline(always)]
    fn nonres(&self, p: u64) -> bool {
        let r = if p < (1u64 << 32) { let low = self.m.wrapping_mul(p); ((low as u128 * self.q as u128) >> 64) as usize } else { (p % self.q as u64) as usize };
        (self.qr[r >> 6] >> (r & 63)) & 1 == 0
    }
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for &p in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] { if n % p == 0 { return n == p; } }
    let mut d = n - 1; let mut s = 0; while d % 2 == 0 { d /= 2; s += 1; }
    'w: for &a in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        for _ in 0..s - 1 { x = ((x as u128 * x as u128) % n as u128) as u64; if x == n - 1 { continue 'w; } }
        return false;
    }
    true
}
fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut r: u64 = 1; b %= m;
    while e > 0 { if e & 1 == 1 { r = ((r as u128 * b as u128) % m as u128) as u64; } b = ((b as u128 * b as u128) % m as u128) as u64; e >>= 1; }
    r
}

// odd-only segmented sieve: calls f(p) for every odd prime p with lo < p <= hi, ascending
fn for_primes<F: FnMut(u64)>(lo: u64, hi: u64, base: &[u32], f: &mut F) {
    const SEG: u64 = 1 << 18; // odd numbers per segment
    let mut start = (lo + 1) | 1; // first odd > lo
    let mut seg = vec![true; SEG as usize];
    while start <= hi {
        let cnt = (((hi - start) / 2 + 1).min(SEG)) as usize;
        for b in seg[..cnt].iter_mut() { *b = true; }
        let top = start + 2 * (cnt as u64 - 1);
        for &q in base.iter().skip(1) {
            let q = q as u64;
            if q * q > top { break; }
            let mut m = if start <= q * q { q * q } else { ((start + q - 1) / q) * q };
            if m % 2 == 0 { m += q; }
            let mut idx = ((m - start) / 2) as usize;
            while idx < cnt { seg[idx] = false; idx += q as usize; }
        }
        for i in 0..cnt { if seg[i] { let p = start + 2 * i as u64; if p > 1 { f(p); } } }
        start = top + 2;
    }
}

fn small_primes(lim: usize) -> Vec<u32> {
    let mut c = vec![false; lim + 1]; let mut v = Vec::new();
    for n in 2..=lim { if !c[n] { v.push(n as u32); let mut m = n * n; while m <= lim { c[m] = true; m += n; } } }
    v
}

struct W { idx: Vec<u16>, s: u128, syn: u128, mask: u128, i: usize, n1: u32, leaf: u64, kap: u64, js: Vec<(usize, usize)>, skip: bool, wid: usize }

struct Cfg {
    x: u64, nk: usize, law: bool, p: Vec<u32>, w: Vec<u128>, two: u128, rs: Vec<u128>, qt: Vec<Q>,
}

struct St {
    leaves: u64, processed: u64, nsup: u64, nwide: u64, nnarrow: u64, ndead: u64, keyhits: u64, massrej: u64,
    f128: u64, full: u64, qpass: u64, n59: u64, amb: u64, t0: Instant, last: f64,
    n1cnt: [u64; 4], supn1: [u64; 4], narrow_probes: u64, narrow_lookups: u64, wide_probe_elems: u64, tjoin: f64, tnarrow: f64, tbuild: f64, njoin: u64,
    flagged: u64, ovfprobes: u64,
    hits: Vec<(u64, u64, usize)>, // (u, v, processed-ordinal) records of F128 hits
}

#[inline(always)]
fn keybits(qt: &[Q], p: u64, nk: usize) -> u64 {
    let mut k = 0u64;
    for c in 1..=nk { if qt[c].nonres(p) { k |= 1u64 << (c - 1); } }
    k
}
fn r128(qt: &[Q], p: u64) -> u128 {
    let mut k = 0u128;
    for c in 1..128 { if qt[c].nonres(p) { k |= 1u128 << c; } }
    k
}

fn full_check(list: &[u64]) -> (bool, usize) {
    let mut bad = 0usize;
    for &l in list {
        if l == 2 { continue; }
        let mut prod: u64 = 1;
        for &x in list { if x != l { prod = ((prod as u128 * (x % l) as u128) % l as u128) as u64; } }
        if powmod(prod, (l - 1) / 2, l) != 1 { bad += 1; }
    }
    (bad == 0, bad)
}
// necessary condition of (Q): N' +- 2N are squares; tested modulo 16 and modulo the primes 3..199
fn q_mod_ok(list: &[u64]) -> bool {
    let mut mods: Vec<u64> = vec![16];
    for m in 3..200u64 { if is_prime(m) { mods.push(m); } }
    for &m in &mods {
        let mut n: u64 = 1; let mut d: u64 = 0;
        for (a, &x) in list.iter().enumerate() {
            n = n * (x % m) % m;
            let mut t: u64 = 1;
            for (b, &y) in list.iter().enumerate() { if a != b { t = t * (y % m) % m; } }
            d = (d + t) % m;
        }
        for sgn in 0..2 {
            let v = if sgn == 0 { (d + 2 * n) % m } else { (d + m * 2 - 2 * n % m) % m };
            let ok = if m == 16 { matches!(v, 0 | 1 | 4 | 9) } else { v == 0 || powmod(v, (m - 1) / 2, m) == 1 };
            if !ok { return false; }
        }
    }
    true
}
// ---------------------------------------------------------------------------------------------------------------
// Bucket table of one (class mod 4, key shard).  Key layout (nk bits, bit c-1 = coordinate c):
//   low ks bits  = shard id;  rest = key >> ks (nr = nk-ks bits);  bucket = rest >> lowb (tb bits);
//   fp = (rest & (2^lowb-1)) & (2^fpb-1), fpb = min(15, lowb).  exact <=> lowb <= 15 (then bucket+fp+shard = whole key).
// A bucket is one u64 = 4 lanes of u16; an occupied lane holds fp (<= 0x7FFF), an empty lane 0xFFFF; lanes are filled
// from lane 0; the 5th and later elements of a bucket go to the overflow list ovf (sorted by bucket).
// XOR by kappa maps bucket b to b ^ kt and fp to fp ^ kf: a translation, so a pair (a,b) with key(a)^key(b) = kappa
// sits in buckets (j, j^kt) with fp_a ^ kf = fp_b.  Nothing else is used by the join.
struct Tab { tb: usize, n: usize, tab: Vec<u64>, cum: Vec<u32>, pr: Vec<u32>, ph: Vec<u8>, ovf: Vec<(u32, u16, u64)> }
const LANES: u64 = 0x0001_0001_0001_0001;
#[inline(always)]
fn lane(w: u64, l: usize) -> u16 { (w >> (16 * l)) as u16 }
#[inline(always)]
fn occ(w: u64) -> usize { let mut n = 0; while n < 4 && lane(w, n) != 0xFFFF { n += 1; } n }
impl Tab {
    #[inline(always)]
    fn prime_at(&self, b: usize, l: usize) -> u64 {
        let mut idx = self.cum[b >> 2] as usize;
        for bb in (b & !3)..b { idx += occ(self.tab[bb]); }
        idx += l;
        let h = if self.ph.is_empty() { 0 } else { self.ph[idx] as u64 };
        (((h << 32) | self.pr[idx] as u64) << 1) | 1
    }
    // all primes of the table with bucket b and fingerprint fp
    #[inline(always)]
    fn lookup<F: FnMut(u64)>(&self, b: usize, fp: u16, f: &mut F) {
        let w = self.tab[b];
        let t = w ^ (fp as u64).wrapping_mul(LANES);
        if t.wrapping_sub(LANES) & !t & 0x8000_8000_8000_8000 != 0 {
            for l in 0..4 { let x = lane(w, l); if x == 0xFFFF { break; } if x == fp { f(self.prime_at(b, l)); } }
        }
        if (w >> 48) as u16 != 0xFFFF && !self.ovf.is_empty() {
            let mut i = self.ovf.partition_point(|e| (e.0 as usize) < b);
            while i < self.ovf.len() && self.ovf[i].0 as usize == b { if self.ovf[i].1 == fp { f(self.ovf[i].2); } i += 1; }
        }
    }
}

fn rss_kb() -> String {
    let o = std::process::Command::new("ps").args(["-o", "rss=", "-p", &std::process::id().to_string()]).output().ok();
    match o { Some(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(), None => String::from("?") }
}

fn build_tab(c: &Cfg, base: &[u32], pmin: u64, class: usize, shard: u64, ks: usize, tb: usize, nest: usize) -> Tab {
    let nk = c.nk; let nr = nk - ks; let lowb = nr - tb; let fpb = lowb.min(15); let fpm = (1u64 << fpb) - 1;
    let big = c.x >= (1u64 << 33);
    let mut tbk: Vec<u32> = Vec::with_capacity(nest); let mut tfp: Vec<u16> = Vec::with_capacity(nest);
    let mut tpr: Vec<u32> = Vec::with_capacity(nest); let mut tph: Vec<u8> = Vec::new();
    {
        let mut f = |p: u64| {
            let cl = if p & 3 == 1 { 0 } else { 1 };
            if cl != class { return; }
            if ks > 0 && keybits(&c.qt, p, ks) != shard { return; }
            let k = keybits(&c.qt, p, nk) >> ks;
            tbk.push((k >> lowb) as u32); tfp.push((k & fpm) as u16); tpr.push((p >> 1) as u32); if big { tph.push((p >> 33) as u8); }
        };
        for_primes(pmin, c.x, base, &mut f);
    }
    let n = tbk.len(); let nb = 1usize << tb;
    let mut start = vec![0u32; nb + 1];
    {
        let mut cnt = vec![0u8; nb];
        for &b in &tbk { let x = &mut cnt[b as usize]; if *x < 4 { *x += 1; } }
        for b in 0..nb { start[b + 1] = start[b] + cnt[b] as u32; }
    }
    let nmain = start[nb] as usize;
    let mut tab = vec![!0u64; nb]; let mut pr = vec![0u32; nmain]; let mut ph = if big { vec![0u8; nmain] } else { vec![] };
    let mut ovf: Vec<(u32, u16, u64)> = Vec::new();
    for e in 0..n {
        let b = tbk[e] as usize; let w = tab[b]; let f = occ(w);
        if f < 4 {
            tab[b] = (w & !(0xFFFFu64 << (16 * f))) | ((tfp[e] as u64) << (16 * f));
            let idx = start[b] as usize + f; pr[idx] = tpr[e]; if big { ph[idx] = tph[e]; }
        } else {
            let h = if big { tph[e] as u64 } else { 0 };
            ovf.push((b as u32, tfp[e], (((h << 32) | tpr[e] as u64) << 1) | 1));
        }
    }
    let cum: Vec<u32> = (0..=nb / 4).map(|j| start[4 * j]).collect();
    ovf.sort_by_key(|e| e.0);
    Tab { tb, n, tab, cum, pr, ph, ovf }
}

// flags every vector index i (buckets 2i, 2i+1 of the A chunk) that has a lane of A^kf equal to a lane of the partner
// B buckets (2i^ktl, (2i+1)^ktl); a superset is allowed (the caller re-tests in scalar code), a miss is not.
#[cfg(target_arch = "aarch64")]
#[inline(never)]
unsafe fn scan_chunk(a: *const u64, b: *const u64, nvec: usize, ktl: usize, kf: u16, out: &mut Vec<u32>) {
    use std::arch::aarch64::*;
    let kk = vdupq_n_u16(kf);
    let sw = ktl & 1 == 1; let kx = ktl >> 1;
    let a = a as *const u16; let b = b as *const u16;
    macro_rules! one { ($i:expr) => {{
        let x = veorq_u16(vld1q_u16(a.add(8 * $i)), kk);
        let mut vb = vld1q_u16(b.add(8 * ($i ^ kx)));
        if sw { vb = vextq_u16::<4>(vb, vb); }
        let b1 = vrev32q_u16(vb);
        let b2 = vreinterpretq_u16_u32(vrev64q_u32(vreinterpretq_u32_u16(vb)));
        let b3 = vrev32q_u16(b2);
        vorrq_u16(vorrq_u16(vceqq_u16(x, vb), vceqq_u16(x, b1)), vorrq_u16(vceqq_u16(x, b2), vceqq_u16(x, b3)))
    }} }
    let mut i = 0usize;
    while i + 4 <= nvec {
        let m = vorrq_u16(vorrq_u16(one!(i), one!(i + 1)), vorrq_u16(one!(i + 2), one!(i + 3)));
        if vmaxvq_u16(m) != 0 { out.push(i as u32); out.push(i as u32 + 1); out.push(i as u32 + 2); out.push(i as u32 + 3); }
        i += 4;
    }
    while i < nvec { if vmaxvq_u16(one!(i)) != 0 { out.push(i as u32); } i += 1; }
}
#[cfg(not(target_arch = "aarch64"))]
unsafe fn scan_chunk(_a: *const u64, _b: *const u64, nvec: usize, _ktl: usize, _kf: u16, out: &mut Vec<u32>) {
    for i in 0..nvec { out.push(i as u32); }
}

// ---- optional disk cache of built tables (raw little-endian arrays; same machine only) ----
fn wr<T: Copy>(f: &mut std::fs::File, v: &[T]) {
    use std::io::Write;
    let bytes = unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * std::mem::size_of::<T>()) };
    f.write_all(bytes).unwrap();
}
fn rd<T: Copy + Default>(f: &mut std::fs::File, n: usize) -> Vec<T> {
    use std::io::Read;
    let mut v = vec![T::default(); n];
    let bytes = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n * std::mem::size_of::<T>()) };
    f.read_exact(bytes).unwrap();
    v
}
fn save_tab(path: &str, t: &Tab) {
    let tmp = format!("{}.tmp{}", path, std::process::id());
    {
        let mut f = std::fs::File::create(&tmp).unwrap();
        let hdr: [u64; 7] = [t.tb as u64, t.n as u64, t.tab.len() as u64, t.cum.len() as u64, t.pr.len() as u64, t.ph.len() as u64, t.ovf.len() as u64];
        wr(&mut f, &hdr); wr(&mut f, &t.tab); wr(&mut f, &t.cum); wr(&mut f, &t.pr); wr(&mut f, &t.ph);
        let o1: Vec<u64> = t.ovf.iter().map(|e| ((e.0 as u64) << 16) | e.1 as u64).collect();
        let o2: Vec<u64> = t.ovf.iter().map(|e| e.2).collect();
        wr(&mut f, &o1); wr(&mut f, &o2);
    }
    std::fs::rename(&tmp, path).unwrap();
}
fn load_tab(path: &str) -> Option<Tab> {
    let mut f = std::fs::File::open(path).ok()?;
    let h: Vec<u64> = rd(&mut f, 7);
    let tab: Vec<u64> = rd(&mut f, h[2] as usize); let cum: Vec<u32> = rd(&mut f, h[3] as usize);
    let pr: Vec<u32> = rd(&mut f, h[4] as usize); let ph: Vec<u8> = rd(&mut f, h[5] as usize);
    let o1: Vec<u64> = rd(&mut f, h[6] as usize); let o2: Vec<u64> = rd(&mut f, h[6] as usize);
    let ovf = o1.iter().zip(o2.iter()).map(|(&a, &p)| ((a >> 16) as u32, (a & 0xFFFF) as u16, p)).collect();
    Some(Tab { tb: h[0] as usize, n: h[1] as usize, tab, cum, pr, ph, ovf })
}
fn get_tab(c: &Cfg, base: &[u32], pmin: u64, class: usize, shard: u64, ks: usize, tb: usize, nest: usize, cache: &str) -> Tab {
    if cache.is_empty() { return build_tab(c, base, pmin, class, shard, ks, tb, nest); }
    let path = format!("{}/t_{}_{}_{}_{}_{}_{}.bin", cache, c.x, c.nk, ks, tb, class, shard);
    if let Some(t) = load_tab(&path) { assert!(t.tb == tb); return t; }
    let t = build_tab(c, base, pmin, class, shard, ks, tb, nest);
    save_tab(&path, &t);
    t
}

struct Ctx {
    c: Cfg, st: St,
    sh: u64, nsh: u64, start: u64, wtype_sel: i32, narrowmax: usize, ptab: Vec<u32>, wt: Vec<u128>, kutab: Vec<u64>,
    ks: usize, tb: usize, gbits: usize, scalar: bool,
    pass: u32, cur_leaf: u64, cur_proc: u64, count_np: bool, wide: Vec<W>, bt: Tab, bcl: usize, bsh: u64,
    bins: Vec<Vec<(u64, u32, u32, u16)>>, binsh: usize, bino: Vec<usize>, pending: Vec<(u64, u32, u64)>, pidx: usize,
    plant: usize, plants: Vec<(usize, u64, u64, usize)>, // (ordinal, u0, v0, wordinal)
    neg: String, dumpw: bool, find: Vec<u32>, dumpkh: usize, sample: usize, nsamp: usize, rng: u64, sampmod: u64,
}

impl Ctx {
    // classes of (u,v) allowed for W: list of (class(u), class(v)); class 0 = 1 mod 4, 1 = 3 mod 4
    fn joins(&self, n1: u32) -> Vec<(usize, usize)> {
        if !self.c.law { return vec![(0, 0), (1, 1), (0, 1)]; }
        match n1 % 4 { 0 => vec![(0, 0)], 1 => vec![(0, 1)], 2 => vec![(1, 1)], _ => vec![] }
    }

    // UNCHANGED from program B: coordinates of W above nk, exact mass test, Euler on all 61 primes, (Q) mod 16 and small primes
    fn final_hit(&mut self, w: &W, pu: u64, pv: u64, wid: usize) {
        if self.dumpkh > 0 {
            self.dumpkh -= 1;
            let vec = w.syn ^ r128(&self.c.qt, pu) ^ r128(&self.c.qt, pv);
            let okc = vec & w.mask == 0;
            println!("KH [{},{},{},{:?}],", okc as u8, pu, pv, w.idx.iter().map(|&i| self.c.p[i as usize]).collect::<Vec<_>>());
        }
        let qt = &self.c.qt;
        let mut m = w.mask >> (self.c.nk + 1) << (self.c.nk + 1);
        while m != 0 {
            let c = m.trailing_zeros() as usize; m &= m - 1;
            let b = qt[c].nonres(pu) ^ qt[c].nonres(pv) ^ ((w.syn >> c) & 1 == 1);
            if b { return; }
        }
        let wu = (1u128 << SB) / pu as u128; let wv = (1u128 << SB) / pv as u128;
        if w.s + wu + wv + SLACK <= self.c.two { self.st.massrej += 1; return; }
        self.st.f128 += 1;
        let mut list: Vec<u64> = w.idx.iter().map(|&i| self.c.p[i as usize] as u64).collect();
        list.push(pu); list.push(pv);
        let (ok, bad) = full_check(&list);
        println!("F128 full={} bad={} U={:?}", ok as u8, bad, list);
        if ok { self.st.full += 1; let q = q_mod_ok(&list); if q { self.st.qpass += 1; } println!("QMOD pass={} U={:?}", q as u8, list); }
        self.st.hits.push((pu.min(pv), pu.max(pv), wid));
    }

    // all W of `list` (indices into wide) against table a (class of u) and table b (class of v).
    // dedup: a and b are the same table (same class, same shard): every unordered pair appears twice, keep pu < pv.
    fn join(&mut self, wide: &[W], a: &Tab, b: &Tab, list: &mut Vec<usize>, dedup: bool) {
        let t1 = Instant::now();
        let nk = self.c.nk; let ks = self.ks; let tb = self.tb; let nr = nk - ks; let lowb = nr - tb;
        let fpm = (1u64 << lowb.min(15)) - 1; let exact = lowb <= 15;
        let cbk = if tb > self.gbits { tb - self.gbits } else { 1 }.max(1);
        let nch = 1usize << (tb - cbk); let csz = 1usize << cbk; let nvec = csz / 2;
        let ktof = |w: &W| ((w.kap >> ks) >> lowb) as usize;
        list.sort_by_key(|&wi| (ktof(&wide[wi]) >> cbk, wi));
        let ao: Vec<usize> = (0..=nch).map(|c| a.ovf.partition_point(|e| (e.0 as usize) < (c << cbk))).collect();
        let bo: Vec<usize> = (0..=nch).map(|c| b.ovf.partition_point(|e| (e.0 as usize) < (c << cbk))).collect();
        let mut flag: Vec<u32> = Vec::new();
        let mut cands: Vec<(usize, u64, u64)> = Vec::new();
        let mut g0 = 0;
        while g0 < list.len() {
            let kh = ktof(&wide[list[g0]]) >> cbk;
            let mut g1 = g0; while g1 < list.len() && ktof(&wide[list[g1]]) >> cbk == kh { g1 += 1; }
            for c in 0..nch {
                let cp = c ^ kh; let ba = c << cbk; let bb = cp << cbk;
                for &wi in &list[g0..g1] {
                    let w = &wide[wi];
                    let ktl = ktof(w) & (csz - 1); let kf = ((w.kap >> ks) & fpm) as u16;
                    flag.clear();
                    if self.scalar { for i in 0..nvec { flag.push(i as u32); } }
                    else { unsafe { scan_chunk(a.tab.as_ptr().add(ba), b.tab.as_ptr().add(bb), nvec, ktl, kf, &mut flag); } }
                    self.st.flagged += flag.len() as u64;
                    for &i in &flag {
                        for h in 0..2usize {
                            let ja = ba + 2 * i as usize + h; let jb = bb + ((2 * i as usize + h) ^ ktl);
                            let wa = a.tab[ja]; let wb = b.tab[jb];
                            for la in 0..4 {
                                let fa = lane(wa, la); if fa == 0xFFFF { break; }
                                let t = fa ^ kf;
                                for lb in 0..4 {
                                    let fb = lane(wb, lb); if fb == 0xFFFF { break; }
                                    if fb == t { cands.push((wi, a.prime_at(ja, la), b.prime_at(jb, lb))); }
                                }
                            }
                        }
                    }
                    // overflow elements of a (chunk c) against main and overflow of b
                    for e in &a.ovf[ao[c]..ao[c + 1]] {
                        let jb = bb + ((e.0 as usize - ba) ^ ktl); let t = e.1 ^ kf; let wb = b.tab[jb];
                        let z = wb ^ (t as u64).wrapping_mul(LANES); // a zero lane <=> an occupied lane equal to t (t <= 0x7FFF)
                        if z.wrapping_sub(LANES) & !z & 0x8000_8000_8000_8000 != 0 {
                            for lb in 0..4 { let fb = lane(wb, lb); if fb == 0xFFFF { break; } if fb == t { cands.push((wi, e.2, b.prime_at(jb, lb))); } }
                        }
                        if lane(wb, 3) != 0xFFFF {
                            let sub = &b.ovf[bo[cp]..bo[cp + 1]];
                            let mut k = sub.partition_point(|x| (x.0 as usize) < jb);
                            while k < sub.len() && sub[k].0 as usize == jb { if sub[k].1 == t { cands.push((wi, e.2, sub[k].2)); } k += 1; }
                        }
                    }
                    // overflow elements of b (chunk cp) against main of a
                    for e in &b.ovf[bo[cp]..bo[cp + 1]] {
                        let ja = ba + ((e.0 as usize - bb) ^ ktl); let t = e.1 ^ kf; let wa = a.tab[ja];
                        let z = wa ^ (t as u64).wrapping_mul(LANES);
                        if z.wrapping_sub(LANES) & !z & 0x8000_8000_8000_8000 != 0 {
                            for la in 0..4 { let fa = lane(wa, la); if fa == 0xFFFF { break; } if fa == t { cands.push((wi, a.prime_at(ja, la), e.2)); } }
                        }
                    }
                    self.st.ovfprobes += (ao[c + 1] - ao[c] + bo[cp + 1] - bo[cp]) as u64;
                }
                for &(wi, pu, pv) in &cands {
                    let w = &wide[wi];
                    if pu == pv { continue; }
                    if dedup && pu > pv { continue; }
                    let pmax_w = self.c.p[w.i - 1] as u64;
                    if pu <= pmax_w || pv <= pmax_w { continue; }
                    if !exact && keybits(&self.c.qt, pu, nk) ^ keybits(&self.c.qt, pv, nk) != w.kap { continue; }
                    self.st.keyhits += 1;
                    self.final_hit(w, pu, pv, w.wid);
                }
                cands.clear();
            }
            g0 = g1;
        }
        self.st.njoin += list.len() as u64; self.st.wide_probe_elems += (a.n * list.len()) as u64;
        self.st.tjoin += t1.elapsed().as_secs_f64();
    }

    #[inline(always)]
    fn okc(&self, n1: u32, cb: usize) -> [bool; 2] {
        // okc[cu]: may a prime of class cu be paired with a prime of class cb for this W (same rule as joins())
        if !self.c.law { return [true, true]; }
        match n1 % 4 { 0 => [cb == 0, false], 1 => [cb == 1, cb == 0], 2 => [false, cb == 1], _ => [false, false] }
    }

    // narrow W, pass 1: for each u of the mass range, the lookup of key(u)^kappa in the resident table is queued in the
    // bin of its table chunk (so that a flushed bin works inside one 64 KB chunk).  A fingerprint match is only recorded
    // (leaf, u, v); every other test (v > u, mass, full key) is applied in pass 2 with the W at hand.
    fn narrow_probe(&mut self, i: usize, g: u128, kap: u64, n1: u32, lf: u64) {
        let nk = self.c.nk; let ks = self.ks; let smask = (1u64 << ks) - 1; let nr = nk - ks; let lowb = nr - self.tb;
        let fpm = (1u64 << lowb.min(15)) - 1;
        let csh = self.bsh; let okc = self.okc(n1, self.bcl);
        let len = self.ptab.len();
        let mut u = i; let mut nl = 0u64;
        while u < len {
            let wu = self.wt[u]; let wn = if u + 1 < len { self.wt[u + 1] } else { 0 };
            if wu + wn <= g { break; }
            let cu = if self.ptab[u] & 3 == 1 { 0 } else { 1 };
            let t = self.kutab[u] ^ kap;
            if okc[cu] && t & smask == csh {
                nl += 1;
                let r = t >> ks; let b = (r >> lowb) as u32; let bin = (b >> self.binsh) as usize;
                self.bins[bin].push((lf, b, u as u32, (r & fpm) as u16));
                if self.bins[bin].len() >= 1024 { self.flush(bin); }
            }
            u += 1;
        }
        if self.count_np { self.st.narrow_probes += (u - i) as u64; }
        self.st.narrow_lookups += nl;
    }
    fn flush(&mut self, bin: usize) {
        let bt = &self.bt; let sub = &bt.ovf[self.bino[bin]..self.bino[bin + 1]];
        for &(lf, b, ui, fp) in &self.bins[bin] {
            let b = b as usize; let w = bt.tab[b];
            let z = w ^ (fp as u64).wrapping_mul(LANES);
            if z.wrapping_sub(LANES) & !z & 0x8000_8000_8000_8000 != 0 {
                for l in 0..4 { let x = lane(w, l); if x == 0xFFFF { break; } if x == fp { self.pending.push((lf, ui, bt.prime_at(b, l))); } }
            }
            if lane(w, 3) != 0xFFFF {
                let mut k = sub.partition_point(|x| (x.0 as usize) < b);
                while k < sub.len() && sub[k].0 as usize == b { if sub[k].1 == fp { self.pending.push((lf, ui, sub[k].2)); } k += 1; }
            }
        }
        self.bins[bin].clear();
    }
    // narrow W, pass 2: the recorded fingerprint matches of this leaf, with the tests of program B
    fn narrow_resolve(&mut self, stack: &[u16], i: usize, s: u128, syn: u128, mask: u128, n1: u32, g: u128, kap: u64, wid: usize, lf: u64) {
        let nk = self.c.nk; let lowb = nk - self.ks - self.tb; let exact = lowb <= 15;
        let w = W { idx: stack.to_vec(), s, syn, mask, i, n1, leaf: lf, kap, js: vec![], skip: false, wid };
        while self.pidx < self.pending.len() && self.pending[self.pidx].0 == lf {
            let (_, ui, pv) = self.pending[self.pidx]; self.pidx += 1;
            let u = ui as usize; let pu = self.ptab[u] as u64; let wu = self.wt[u];
            let need = if wu > g { 0 } else { g - wu };
            let t = self.kutab[u] ^ kap;
            if pv > pu && (need == 0 || (1u128 << SB) / pv as u128 > need) && (exact || keybits(&self.c.qt, pv, nk) == t) {
                self.st.keyhits += 1;
                self.final_hit(&w, pu, pv, wid);
            }
        }
    }

    fn leaf(&mut self, stack: &[u16], i: usize, s: u128, syn: u128, mask: u128, n1: u32, mode_run: bool) {
        self.cur_leaf += 1; let lf = self.cur_leaf - 1;
        let collect = self.pass == 0;
        let two = self.c.two;
        if collect {
            self.st.leaves += 1;
            let sup_cert = s > two;
            if sup_cert { self.st.n59 += 1; self.st.supn1[(n1 % 4) as usize] += 1; }
            else if s + SLACK > two { self.st.amb += 1; }
            self.st.n1cnt[(n1 % 4) as usize] += 1;
            if !self.find.is_empty() && stack.len() == self.find.len() && stack.iter().zip(self.find.iter()).all(|(&a, &b)| self.c.p[a as usize] == b) {
                println!("FOUNDLEAF index={} n1={} s_over_2={}", lf, n1, if s > two { "S>2" } else { "S<=2" });
            }
            if self.sample > 0 && self.nsamp < self.sample && lf.wrapping_mul(0x9E3779B97F4A7C15) % self.sampmod == 0 {
                self.nsamp += 1;
                let xx = self.c.x;
                let mut rnd = || { self.rng ^= self.rng << 13; self.rng ^= self.rng >> 7; self.rng ^= self.rng << 17; self.rng };
                let mut pk = [0u64; 2];
                for t in 0..2 { let mut z = (rnd() % (xx - 1_000_000)) | 1; z += 1_000_000; while !is_prime(z) { z += 2; } pk[t] = z; }
                let vec = syn ^ r128(&self.c.qt, pk[0]) ^ r128(&self.c.qt, pk[1]);
                println!("SAMPLE [0x{:032x},{},{},{:?}],", vec, pk[0], pk[1], stack.iter().map(|&i| self.c.p[i as usize]).collect::<Vec<_>>());
            }
        }
        if !mode_run { return; }
        if lf % self.nsh != self.sh || lf < self.start { return; }
        let sup = s + SLACK > two;
        if self.c.law && n1 % 4 == 3 { if collect { self.st.ndead += 1; } return; } // joins(n1) empty: lem l61mod4tails
        let ty = if !self.c.law { -1 } else { (n1 % 4) as i32 };
        if self.wtype_sel >= 0 && ty != self.wtype_sel { return; }
        self.cur_proc += 1;
        let wid = (self.cur_proc - 1) as usize;
        if self.pass == 2 && !(self.pidx < self.pending.len() && self.pending[self.pidx].0 == lf) { return; }
        let g = if sup { 0 } else { two - s - SLACK };
        // narrow iff the u-range ends inside the table and is short
        let mut narrow = false;
        if !sup {
            let len = self.ptab.len();
            let cap = {
                let w = &self.wt; let mut lo = i; let mut hi = len;
                while lo < hi { let m = (lo + hi) / 2; let wn = if m + 1 < len { w[m + 1] } else { 0 }; if w[m] + wn > g { lo = m + 1 } else { hi = m } }
                lo
            };
            if cap < len && cap - i <= self.narrowmax { narrow = true; }
        }
        let nkmask = (1u128 << self.c.nk) - 1;
        if collect { self.st.processed += 1; if sup { self.st.nsup += 1; } }
        if narrow {
            let kap = ((syn >> 1) & nkmask) as u64;
            if collect { self.st.nnarrow += 1; }
            else if self.pass == 1 { self.narrow_probe(i, g, kap, n1, lf); }
            else { self.narrow_resolve(stack, i, s, syn, mask, n1, g, kap, wid, lf); }
            return;
        }
        if !collect { return; }
        let js = self.joins(n1);
        let mut wr = W { idx: stack.to_vec(), s, syn, mask, i, n1, leaf: lf, kap: 0, js: js.clone(), skip: false, wid };
        // planting (test build): override the syndrome of selected W so that a chosen (u0,v0) is the answer
        let mut planted = false;
        if self.plant > 0 {
            let k = self.plants.len();
            if k < self.plant && self.st.nwide as usize == 4 * k + 1 {
                let (ca, cb) = js[0];
                let x = self.c.x;
                let top = x - (x / (self.plant as u64 * 2 + 2)) * (self.plant as u64 - 1 - k as u64);
                let top = if k + 1 == self.plant { x } else { top };
                let pick = |mut z: u64, cl: usize, avoid: u64| -> u64 { loop { z -= 1; if is_prime(z) && ((z & 3 == 1) == (cl == 0)) && z != avoid { return z; } } };
                let v0 = pick(top + 1, cb, 0);
                let u0 = pick(v0 / 2 + 1 + (k as u64) * 1013, ca, v0);
                let (u0, v0) = if u0 < v0 { (u0, v0) } else { (v0, u0) };
                if u0 > self.c.p[i] as u64 {
                    wr.syn = r128(&self.c.qt, u0) ^ r128(&self.c.qt, v0);
                    self.plants.push((k, u0, v0, wid));
                    planted = true;
                    println!("PLANT k={} W-ordinal={} u0={} v0={} classes=({},{})", k, wid, u0, v0, ca, cb);
                }
            }
        }
        let mut kap = ((wr.syn >> 1) & nkmask) as u64;
        if planted && self.neg == "flip" { kap ^= 1u64 << (self.c.nk / 2); }
        if planted && self.neg == "synbit" { wr.syn ^= 1u128 << (self.c.nk + 3); }
        if planted && self.neg == "dropclass" { wr.skip = true; }
        wr.kap = kap;
        self.st.nwide += 1;
        if self.dumpw { println!("WIDE leaf={} n1={} sup={} i={} W={:?}", wr.leaf, n1, sup as u8, i, wr.idx.iter().map(|&j| self.c.p[j as usize]).collect::<Vec<_>>()); }
        self.wide.push(wr);
    }

    fn rec(&mut self, stack: &mut Vec<u16>, j0: usize, cnt: usize, s: u128, syn: u128, mask: u128, n1: u32, mode_run: bool) {
        if cnt == TARGET { self.leaf(stack, j0, s, syn, mask, n1, mode_run); return; }
        let rem = TARGET - cnt;
        let mut j = j0;
        loop {
            assert!(j + rem + 2 < PRE);
            // best completion: rem consecutive primes from j, then the two next primes
            let mut best = s + SLACK + self.c.w[j + rem] + self.c.w[j + rem + 1];
            for k in j..j + rem { best += self.c.w[k]; }
            if best <= self.c.two { break; }
            let nsyn = syn ^ self.c.rs[j];
            let nmask = if j >= 1 && j < 128 { mask | (1u128 << j) } else { mask };
            let nn1 = n1 + (self.c.p[j] & 3 == 1) as u32;
            stack.push(j as u16);
            let ss = s + self.c.w[j];
            self.rec(stack, j + 1, cnt + 1, ss, nsyn, nmask, nn1, mode_run);
            stack.pop();
            j += 1;
        }
    }

    fn enumerate(&mut self, f173: bool, run: bool, pass: u32) {
        self.pass = pass; self.cur_leaf = 0; self.cur_proc = 0;
        let mut stack: Vec<u16> = Vec::new();
        if f173 {
            let (mut s, mut syn, mut mask, mut n1) = (0u128, 0u128, 0u128, 0u32);
            for j in 0..40 { stack.push(j as u16); s += self.c.w[j]; syn ^= self.c.rs[j]; if j >= 1 { mask |= 1u128 << j; } n1 += (self.c.p[j] & 3 == 1) as u32; }
            assert!(self.c.p[39] == 173);
            self.rec(&mut stack, 40, 40, s, syn, mask, n1, run);
        } else {
            self.rec(&mut stack, 0, 0, 0, 0, 0, 0, run);
        }
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    if a.len() < 4 { eprintln!("usage: hgtb2 count|run X F73|F173 [--ks s] [--bsel lo hi] [--shard i n] [--tb t] [--g bits] [--scalar] [--nonarrow] ..."); return; }
    let mode = a[1].clone();
    let x: u64 = a[2].parse().unwrap();
    let fsel = a[3].clone(); // F73 or F173
    let mut sh = 0u64; let mut nsh = 1u64; let mut start = 0u64; let mut law = true; let mut wtype: i32 = -1;
    let mut narrowmax = 500_000usize; let mut ucap: u64 = 4_000_000; let mut plant = 0usize; let mut neg = String::new();
    let mut cache = String::new(); let mut keepcache = false;
    let mut dumpw = false; let mut classes = String::from("auto"); let mut find: Vec<u32> = vec![];
    let mut dumpkh = 0usize; let mut sample = 0usize; let mut seed = 88172645463325252u64;
    let mut ks = 0usize; let mut tbo = 0usize; let mut gbits = 6usize; let mut scalar = false; let mut nonarrow = false;
    let mut bsel: (usize, usize) = (0, usize::MAX);
    let mut i = 4;
    while i < a.len() {
        match a[i].as_str() {
            "--shard" => { sh = a[i + 1].parse().unwrap(); nsh = a[i + 2].parse().unwrap(); i += 2; }
            "--start" => { start = a[i + 1].parse().unwrap(); i += 1; }
            "--nolaw" => { law = false; }
            "--wtype" => { wtype = a[i + 1].parse().unwrap(); i += 1; }
            "--narrowmax" => { narrowmax = a[i + 1].parse().unwrap(); i += 1; }
            "--ucap" => { ucap = a[i + 1].parse().unwrap(); i += 1; }
            "--plant" => { plant = a[i + 1].parse().unwrap(); i += 1; }
            "--neg" => { neg = a[i + 1].clone(); i += 1; }
            "--dumpw" => { dumpw = true; }
            "--dumpkh" => { dumpkh = a[i + 1].parse().unwrap(); i += 1; }
            "--sample" => { sample = a[i + 1].parse().unwrap(); i += 1; }
            "--seed" => { seed = a[i + 1].parse().unwrap(); i += 1; }
            "--find" => { find = a[i + 1].split(',').map(|s| s.parse().unwrap()).collect(); i += 1; }
            "--classes" => { classes = a[i + 1].clone(); i += 1; }
            "--ks" => { ks = a[i + 1].parse().unwrap(); i += 1; }
            "--tb" => { tbo = a[i + 1].parse().unwrap(); i += 1; }
            "--g" => { gbits = a[i + 1].parse().unwrap(); i += 1; }
            "--scalar" => { scalar = true; }
            "--nonarrow" => { nonarrow = true; }
            "--cache" => { cache = a[i + 1].clone(); i += 1; }
            "--keepcache" => { keepcache = true; }
            "--bsel" => { bsel = (a[i + 1].parse().unwrap(), a[i + 2].parse().unwrap()); i += 2; }
            _ => panic!("option {}", a[i]),
        }
        i += 1;
    }
    let f173 = fsel == "F173";
    let nk: usize = if f173 { 39 } else { 20 };
    let t0 = Instant::now();
    let sp = small_primes(((x as f64).sqrt() as usize + 100).max(PRE * 20));
    let p: Vec<u32> = sp[..PRE.max(130)].to_vec();
    let scale: u128 = 1u128 << SB;
    let w: Vec<u128> = p.iter().map(|&q| scale / q as u128).collect();
    // Legendre tables
    let mut qt: Vec<Q> = Vec::new();
    qt.push(Q { q: 2, m: u64::MAX / 2 + 1, qr: [!0; 12] });
    for c in 1..128usize {
        let q = p[c] as usize; let mut qr = [0u64; 12];
        qr[0] |= 1; // residue 0 counts as "not a non-residue"
        for z in 1..q { let r = (z * z) % q; qr[r >> 6] |= 1u64 << (r & 63); }
        qt.push(Q { q: q as u32, m: u64::MAX / q as u64 + 1, qr });
    }
    let mut rs = vec![0u128; p.len()];
    for idx in 0..p.len() { for c in 1..128 { if qt[c].nonres(p[idx] as u64) { rs[idx] |= 1u128 << c; } } }
    let cfg = Cfg { x, nk, law, p, w, two: 2 * scale, rs, qt };
    let st = St { leaves: 0, processed: 0, nsup: 0, nwide: 0, nnarrow: 0, ndead: 0, keyhits: 0, massrej: 0, f128: 0, full: 0, qpass: 0,
        n59: 0, amb: 0, t0, last: 0.0, n1cnt: [0; 4], supn1: [0; 4], narrow_probes: 0, narrow_lookups: 0, wide_probe_elems: 0, tjoin: 0.0, tnarrow: 0.0, tbuild: 0.0, njoin: 0,
        flagged: 0, ovfprobes: 0, hits: vec![] };
    // prime table for narrow W
    let mut ptab: Vec<u32> = Vec::new();
    let mut wt: Vec<u128> = Vec::new();
    let mut kutab: Vec<u64> = Vec::new();
    let run = mode == "run";
    if run {
        let lim = ucap.min(x);
        ptab.push(2);
        let mut f = |q: u64| { ptab.push(q as u32); };
        for_primes(2, lim, &sp[..], &mut f);
        wt = ptab.iter().map(|&q| scale / q as u128).collect();
        kutab = ptab.iter().map(|&q| keybits(&cfg.qt, q as u64, nk)).collect();
    }
    // table geometry: buckets = 2^tb per (class, shard), mean occupancy in (0.8, 1.6]
    let nsha = 1usize << ks; let nr = nk - ks;
    let nper = (x as f64) / ((x as f64).ln() - 1.1) / 2.0 / nsha as f64;
    let mut tb = ((nper / 1.6).log2().ceil().max(2.0)) as usize;
    if tbo > 0 { tb = tbo; }
    let tb = tb.min(nr).max(2);
    let mut ctx = Ctx { c: cfg, st, sh, nsh, start, wtype_sel: wtype, narrowmax, ptab, wt, kutab, ks, tb, gbits, scalar,
        bins: vec![], binsh: 0, bino: vec![], pending: vec![], pidx: 0,
        pass: 0, cur_leaf: 0, cur_proc: 0, count_np: false, wide: vec![], bt: Tab { tb, n: 0, tab: vec![], cum: vec![], pr: vec![], ph: vec![], ovf: vec![] }, bcl: 0, bsh: 0,
        plant, plants: vec![], neg, dumpw, find, dumpkh, sample, nsamp: 0, rng: seed, sampmod: 737_458_509 / (sample as u64 + 1) + 1 };
    // pass 0: enumeration, counts, collection of the wide W
    ctx.enumerate(f173, run, 0);
    {
        let st = &ctx.st;
        println!("COUNT leaves={} supercritical(S>2)={} ambiguous={} n1mod4(all)={:?} n1mod4(sup)={:?}", st.leaves, st.n59, st.amb, st.n1cnt, st.supn1);
    }
    if run {
        eprintln!("collected wide={} t={:.1}s  geometry: ks={} tb={} lowbits={} exact={} est.occupancy={:.2}", ctx.wide.len(), t0.elapsed().as_secs_f64(), ks, tb, nr - tb, (nr - tb <= 15) as u8, nper / (1u64 << tb) as f64);
        let want = match classes.as_str() { "auto" => if !law { [true, true] } else { match wtype { 0 => [true, false], 1 => [true, true], 2 => [false, true], _ => [true, true] } }, "1" => [true, false], "3" => [false, true], _ => [true, true] };
        let pmin: u64 = if f173 { 173 } else { 73 };
        let nest = (nper * 1.12) as usize + 4096;
        let wide = std::mem::take(&mut ctx.wide);
        if !cache.is_empty() {
            // build every table once, alone in memory, and keep it on disk (nothing else is resident here)
            std::fs::create_dir_all(&cache).unwrap();
            for cl in 0..2usize { if !want[cl] { continue; } for c in 0..nsha {
                let tb0 = Instant::now();
                let t = get_tab(&ctx.c, &sp, pmin, cl, c as u64, ks, tb, nest, &cache);
                ctx.st.tbuild += tb0.elapsed().as_secs_f64();
                eprintln!("cache table class={} shard={} n={} ovf={} {:.1}s RSS_KB={}", cl, c, t.n, t.ovf.len(), tb0.elapsed().as_secs_f64(), rss_kb());
            } }
        }
        let smask = (1u64 << ks) - 1;
        let mut first_narrow = true;
        for cb in 0..2usize {
            if !want[cb] { continue; }
            for cp in 0..nsha {
                let bidx = cb * nsha + cp;
                if bidx < bsel.0 || bidx >= bsel.1 { continue; }
                let tb0 = Instant::now();
                let bt = get_tab(&ctx.c, &sp, pmin, cb, cp as u64, ks, tb, nest, &cache);
                ctx.st.tbuild += tb0.elapsed().as_secs_f64();
                eprintln!("B table class={} shard={} n={} ovf={} build {:.1}s RSS_KB={} t={:.0}s", cb, cp, bt.n, bt.ovf.len(), tb0.elapsed().as_secs_f64(), rss_kb(), t0.elapsed().as_secs_f64());
                ctx.bt = bt; ctx.bcl = cb; ctx.bsh = cp as u64;
                if !nonarrow {
                    let tn = Instant::now();
                    ctx.count_np = first_narrow; first_narrow = false;
                    ctx.binsh = tb.min(13); let nbin = 1usize << (tb - ctx.binsh);
                    if ctx.bins.len() != nbin { ctx.bins = (0..nbin).map(|_| Vec::with_capacity(1024)).collect(); }
                    ctx.bino = (0..=nbin).map(|c| ctx.bt.ovf.partition_point(|e| (e.0 as usize) < (c << ctx.binsh))).collect();
                    ctx.enumerate(f173, true, 1);
                    for bin in 0..nbin { ctx.flush(bin); }
                    ctx.st.tnarrow += tn.elapsed().as_secs_f64();
                    eprintln!("  narrow pass 1 done: lookups so far {} recorded matches {} {:.1}s", ctx.st.narrow_lookups, ctx.pending.len(), tn.elapsed().as_secs_f64());
                }
                let bt = std::mem::replace(&mut ctx.bt, Tab { tb, n: 0, tab: vec![], cum: vec![], pr: vec![], ph: vec![], ovf: vec![] });
                for ca in 0..2usize {
                    if !want[ca] { continue; }
                    for c in 0..nsha {
                        if ca == cb && c > cp { continue; }
                        let mut list: Vec<usize> = (0..wide.len()).filter(|&wi| { let w = &wide[wi]; !w.skip && w.js.contains(&(ca, cb)) && (w.kap & smask) == (c ^ cp) as u64 }).collect();
                        if list.is_empty() { continue; }
                        if ca == cb && c == cp { ctx.join(&wide, &bt, &bt, &mut list, true); }
                        else {
                            let tb1 = Instant::now();
                            let at = get_tab(&ctx.c, &sp, pmin, ca, c as u64, ks, tb, nest, &cache);
                            ctx.st.tbuild += tb1.elapsed().as_secs_f64();
                            eprintln!("  A table class={} shard={} n={} ovf={} build {:.1}s RSS_KB={}", ca, c, at.n, at.ovf.len(), tb1.elapsed().as_secs_f64(), rss_kb());
                            ctx.join(&wide, &at, &bt, &mut list, false);
                        }
                        let el = ctx.st.t0.elapsed().as_secs_f64();
                        println!("PROGRESS B=({},{}) A=({},{}) W={} joins={} keyhits={} f128={} t={:.0}s", cb, cp, ca, c, list.len(), ctx.st.njoin, ctx.st.keyhits, ctx.st.f128, el);
                    }
                }
            }
        }
        if !nonarrow {
            // pass 2: resolve the recorded narrow matches (one more enumeration, no table needed)
            let tn = Instant::now();
            ctx.bins = vec![];
            ctx.pending.sort();
            ctx.pidx = 0;
            let npend = ctx.pending.len();
            ctx.enumerate(f173, true, 2);
            assert!(ctx.pidx == npend, "narrow matches left unresolved");
            ctx.st.tnarrow += tn.elapsed().as_secs_f64();
            eprintln!("narrow pass 2 done: {} recorded matches resolved {:.1}s", npend, tn.elapsed().as_secs_f64());
        }
        if !cache.is_empty() && !keepcache {
            for cl in 0..2usize { for c in 0..nsha { let _ = std::fs::remove_file(format!("{}/t_{}_{}_{}_{}_{}_{}.bin", cache, x, nk, ks, tb, cl, c)); } }
        }
        let st = &ctx.st;
        let el = st.t0.elapsed().as_secs_f64();
        println!("DONE X={} {} shard={}/{} start={} ks={} tb={} bsel={}..{} leaves={} processed={} sup={} wide={} narrow={} dead={} narrow_probes={} narrow_lookups={} wide_probe_elems={} keyhits={} massrej={} f128={} full={} qmodpass={} t={:.0}s",
            x, fsel, sh, nsh, start, ks, tb, bsel.0, bsel.1.min(2 * nsha), st.leaves, st.processed, st.nsup, st.nwide, st.nnarrow, st.ndead, st.narrow_probes, st.narrow_lookups, st.wide_probe_elems, st.keyhits, st.massrej, st.f128, st.full, st.qpass, el);
        println!("TIMING shard-pair joins={} t_join={:.2}s ({:.2} ms/join) elems_per_join={:.3e} ns/elem={:.3} flagged_vectors={} ovfprobes={} | t_narrow_passes={:.2}s ({:.1} ns/lookup incl. enumeration) | t_build={:.2}s",
            st.njoin, st.tjoin, 1e3 * st.tjoin / st.njoin.max(1) as f64, st.wide_probe_elems as f64 / st.njoin.max(1) as f64, 1e9 * st.tjoin / st.wide_probe_elems.max(1) as f64, st.flagged, st.ovfprobes,
            st.tnarrow, 1e9 * st.tnarrow / st.narrow_lookups.max(1) as f64, st.tbuild);
        for &(k, u0, v0, wid) in &ctx.plants {
            let found = st.hits.iter().any(|&(u, v, w2)| u == u0 && v == v0 && w2 == wid);
            println!("PLANTRESULT k={} W={} u0={} v0={} {}", k, wid, u0, v0, if found { "FOUND" } else { "MISSING" });
        }
    }
}
