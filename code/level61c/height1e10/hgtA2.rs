// hgtA2.rs : height program A2 (bucketed single-pass join) for Erdos #307, level 61.
// Claim tested: no solution with |U| = 61 has max U <= X.
//
// U = W + {u,v}, W = the 59 smallest primes of U, u < v.  Necessary conditions used:
//   (M)  mass:  W is enumerated exactly as in l61v3.rs / hgtA.rs (floor(2^100/p) reciprocals, slack 64 units kept)
//   (P)  U contains every prime <= F (F = 73: lem:l61nec(P);  F = 173: cor:l61n173, UNRELEASED, computer-assisted)
//   (L)  for every odd l in U the Legendre symbol (N/l | l) = +1; linear over F_2 (r(p) in F_2^128, bit c = 1 iff p is a
//        non-residue mod the c-th prime).  Filter: (syn(W) + r(u) + r(v)) & mask(W) = 0; then exact Euler test on all 61.
//   (Mod4) lem:l61mod4tails: n1(W) + e = 2 mod 4, e = #{u,v = 1 mod 4}            (flag bit 0 of the "mod" argument)
//   (Mod8) NEW, a consequence of (L) alone: multiply (N/l | l) = 1 over the 60 odd l of U; by quadratic reciprocity
//        prod_l (2|l) = (-1)^C(t,2), t = #{l in U : l = 3 mod 4}; i.e. #{l in U: l = 3,5 mod 8} = C(t,2) mod 2.
//        It fixes the class of v mod 8 given W and u mod 8.                        (flag bit 1 of the "mod" argument)
// Join (phase C, mode runc): key = coordinates 1..nk (odd primes <= F), common to every support; the pair needs
//   key(u)^key(v) = kappa(W).  Primes are split into npass = 4*2^b buckets  id(x) = (x mod 8 class, low b key bits).
//   Pass i holds the table of ALL primes v <= X with id(v) = i (sorted by the remaining key bits: chunk | fine).
//   All primes u <= X with id(u) <= i are streamed; (W,u) is probed iff the class law allows (cls(u),cls(v)) and
//   coarse(kappa(W)) = coarse(u)^coarse(v).  So every unordered pair of buckets is joined exactly once, every
//   (W, u) is probed at most once in the whole run (no block factor), and each probe stays inside one v-chunk (L2).
//   The probe is exact on all nk key bits (bitset prefilter, then compare of the fine bits); no hashing, no heuristics.
// Phase S (mode runs): the subcritical W with ucap <= ULOW, streamed against contiguous v-blocks, code of hgtA unchanged.
// Usage: hgtA2 runc X F mod wsh nwsh [b=..] [psh=K npsh=N] [plant=N seed=S] [mutkey=B] [mut8=1] [dropcls=C] [samp=N] [rssmax=MB] [nbx=..]
//        hgtA2 runs X F mod wsh nwsh [cap=..]      hgtA2 old ... (hgtA join, for cross-checks)     hgtA2 census X F mod
use std::env;
use std::time::Instant;

const SB: u32 = 100;
const SLACK: u128 = 64;
const TARGET: usize = 59;
const PRE: usize = 6000;
const C64: u64 = 0x9E3779B97F4A7C15;
const SEG: u64 = 1 << 21;

extern "C" {
    fn getrusage(who: i32, r: *mut [i64; 18]) -> i32;
}
fn maxrss_mb() -> f64 {
    let mut a = [0i64; 18];
    unsafe { getrusage(0, &mut a); }
    a[4] as f64 / 1.048576e6 // macOS: bytes
}

struct Cx {
    p: Vec<u64>,
    w: Vec<u128>,
    pre: Vec<u128>,
    r: Vec<u128>,
    noff: Vec<usize>,
    nr: Vec<u8>,
    nf: usize,
    nk: usize,
    two: u128,
    // fast key: groups of coordinates, one table lookup per group
    gm: Vec<u64>,
    goff: Vec<usize>,
    gsh: Vec<u32>,
    gtab: Vec<u8>,
}

impl Cx {
    #[inline]
    fn nrb(&self, x: u64, c: usize) -> u64 {
        let q = self.p[c];
        let m = if x < (1u64 << 32) { ((x as u32) % (q as u32)) as usize } else { (x % q) as usize };
        self.nr[self.noff[c] + m] as u64
    }
    // reference key (one coordinate at a time)
    fn key(&self, x: u64) -> u64 {
        let mut k = 0u64;
        for c in 1..=self.nk { k |= self.nrb(x, c) << (c - 1); }
        k
    }
    #[inline]
    fn fkey(&self, x: u64) -> u64 {
        let mut k = 0u64;
        let ng = self.gm.len();
        // every index is in range by construction of mkgroups (residue < modulus = table length of the group)
        unsafe {
            let (gm, go, gs, tb) = (self.gm.as_ptr(), self.goff.as_ptr(), self.gsh.as_ptr(), self.gtab.as_ptr());
            if x < (1u64 << 32) {
                let y = x as u32;
                for g in 0..ng { k |= (*tb.add(*go.add(g) + (y % *gm.add(g) as u32) as usize) as u64) << *gs.add(g); }
            } else {
                for g in 0..ng { k |= (*tb.add(*go.add(g) + (x % *gm.add(g)) as usize) as u64) << *gs.add(g); }
            }
        }
        k
    }
    #[inline]
    fn coarse(&self, x: u64, ng: usize, bm: u64) -> u64 {
        let mut k = 0u64;
        for g in 0..ng { k |= (self.gtab[self.goff[g] + (x % self.gm[g]) as usize] as u64) << self.gsh[g]; }
        k & bm
    }
    fn mkgroups(&mut self) {
        let mut c = 1usize;
        while c <= self.nk {
            let (c0, mut m) = (c, 1u64);
            while c <= self.nk && c - c0 < 8 && m * self.p[c] <= (1 << 17) { m *= self.p[c]; c += 1; }
            self.gm.push(m);
            self.goff.push(self.gtab.len());
            self.gsh.push((c0 - 1) as u32);
            for r in 0..m {
                let mut by = 0u8;
                for k in c0..c { by |= self.nr[self.noff[k] + (r % self.p[k]) as usize] << (k - c0); }
                self.gtab.push(by);
            }
        }
    }
    fn rvec(&self, x: u64) -> u128 {
        let mut v = 0u128;
        for c in 1..128 { v |= (self.nrb(x, c) as u128) << c; }
        v
    }
}

struct Wr {
    leaf: u64,
    syn: u128,
    mask: u128,
    g: u128,
    sup: bool,
    pat: u8,
    ty: u8, // (n1 mod 4) | (m8 << 2),  m8 = parity of #{odd l in W : l = 3,5 mod 8}
    umin: u64,
    ucap: u64,
    ne: u8,
    ext: [u16; 40],
}

struct En {
    nsh: u64,
    sh: u64,
    mod4: bool,
    store: bool,
    x: u64,
    leaves: u64,
    nsup: u64,
    supcls: [u64; 4],
    subcnt: u64,
    hist: [u64; 20],
    est: [f64; 3],
    out: Vec<Wr>,
    stack: Vec<u16>,
    maxw: usize,
    deadsup: u64,
    stream: bool,
    collect: bool,
    tabs: Vec<Tab>,
    lowu: [Vec<u64>; 2],
    lowk: [Vec<u64>; 2],
    st: St,
    cand: Vec<u32>,
    findw: Vec<u16>,
}

const ULOW: u64 = 1_000_000; // subcritical W with ucap <= ULOW are streamed (never stored)

fn pif(x: f64) -> f64 { if x < 100.0 { x / 4.0 } else { let l = x.ln(); x / (l - 1.0) } }

// n1c: low 16 bits = #{p in W: p = 1 mod 4}, high bits = #{odd p in W: p = 3,5 mod 8}
fn leaf(cx: &Cx, en: &mut En, i: usize, s: u128, syn: u128, mask: u128, n1c: u32) {
    let n1 = n1c & 0xFFFF;
    let m8 = (n1c >> 16) & 1;
    let sup = s + SLACK > cx.two;
    let id = en.leaves;
    en.leaves += 1;
    let g = if sup { 0 } else { cx.two - s - SLACK };
    let ucap: u64 = if sup || g == 0 { u64::MAX } else { let c = (1u128 << 101) / g; if c > u64::MAX as u128 { u64::MAX } else { c as u64 } };
    let pat: u8 = if !en.mod4 { 0xF } else { match n1 % 4 { 0 => 1, 1 => 6, 2 => 8, _ => 0 } };
    if sup {
        en.nsup += 1;
        en.supcls[(n1 % 4) as usize] += 1;
        if pat == 0 { en.deadsup += 1; }
    } else {
        en.subcnt += 1;
        let l = if ucap == u64::MAX { 19 } else { ((ucap as f64).log10().floor() as usize).min(19) };
        en.hist[l] += 1;
        if !en.store {
            let pc = pat.count_ones() as f64 / 2.0;
            for (k, xx) in [1e8f64, 2e9, 1e10].iter().enumerate() {
                let m = if ucap == u64::MAX { *xx } else { (ucap as f64).min(*xx) };
                en.est[k] += pif(m) * pc;
            }
        }
    }
    if !en.store { return; }
    if id % en.nsh != en.sh { return; }
    if !en.findw.is_empty() && en.stack != en.findw { return; }
    if pat == 0 { return; }
    let streamable = !sup && ucap <= ULOW;
    if streamable && !en.stream { return; }
    if !streamable && !en.collect { return; }
    let mut ext = [0u16; 40];
    let ne = en.stack.len();
    for (k, &e) in en.stack.iter().enumerate() { ext[k] = e; }
    let wr = Wr { leaf: id, syn, mask, g, sup, pat, ty: ((n1 % 4) | (m8 << 2)) as u8, umin: cx.p[i], ucap, ne: ne as u8, ext };
    if streamable {
        probe_w(cx, &en.tabs, &en.lowu, &en.lowk, &mut en.st, &wr, &mut en.cand);
    } else {
        if en.out.len() >= en.maxw { eprintln!("too many W stored"); std::process::exit(2); }
        en.out.push(wr);
    }
}

// (hgtA) all probes of one W against the tables of the current v-block, u's taken from the lists uv/uk (sorted, by class)
fn probe_w(cx: &Cx, tabs: &[Tab], uv: &[Vec<u64>; 2], uk: &[Vec<u64>; 2], st: &mut St, wr: &Wr, cand: &mut Vec<u32>) {
    let nkmask: u64 = (1u64 << cx.nk) - 1;
    let kap = (wr.syn >> 1) as u64 & nkmask;
    let kap = if st.mutkey >= 0 { kap ^ (1u64 << st.mutkey) } else { kap };
    for b in 0..4usize {
        if (wr.pat >> b) & 1 == 0 { continue; }
        let (cu, cv) = (b >> 1, b & 1);
        if st.dropcls >= 0 && st.dropcls as usize == cv { continue; }
        let vals = &uv[cu];
        let a0 = vals.partition_point(|&q| q < wr.umin);
        let a1 = vals.partition_point(|&q| q <= wr.ucap);
        if a0 >= a1 { continue; }
        let tab = &tabs[cv];
        if tab.vp.is_empty() { continue; }
        cand.clear();
        let sh = 64 - tab.nbit;
        let keys = &uk[cu][a0..a1];
        for (k, &uk_) in keys.iter().enumerate() {
            let h = (uk_ ^ kap).wrapping_mul(C64);
            let bi = (h >> sh) as usize;
            if (tab.bits[bi >> 6] >> (bi & 63)) & 1 != 0 { cand.push(k as u32); }
        }
        st.probes += keys.len() as u64;
        st.bithits += cand.len() as u64;
        for ci in 0..cand.len() {
            let uidx = a0 + cand[ci] as usize;
            let u = vals[uidx];
            let tk = uk[cu][uidx] ^ kap;
            let h = tk.wrapping_mul(C64);
            let bk = (h >> (64 - tab.nbk)) as usize;
            let fp = ((h >> (64 - tab.nbk - 8)) & 0xFF) as u32;
            for e in tab.off[bk] as usize..tab.off[bk + 1] as usize {
                let en_ = tab.ent[e];
                if en_ >> 24 != fp { continue; }
                st.fpass += 1;
                let v = tab.vlo + tab.vp[(en_ & 0xFFFFFF) as usize] as u64;
                if v <= u { continue; }
                if cx.fkey(v) != tk { continue; }
                handle(cx, st, wr, u, v);
            }
        }
    }
}

fn rec(cx: &Cx, en: &mut En, i: usize, cnt: usize, s: u128, syn: u128, mask: u128, n1: u32) {
    if cnt == TARGET { leaf(cx, en, i, s, syn, mask, n1); return; }
    let rem = TARGET - cnt;
    let mut j = i;
    loop {
        assert!(j + rem + 2 < PRE);
        let best = s + cx.pre[j + rem] - cx.pre[j] + SLACK + cx.w[j + rem] + cx.w[j + rem + 1];
        if best <= cx.two { break; }
        en.stack.push(j as u16);
        let m2 = if j < 128 { mask | (1u128 << j) } else { mask };
        let d1 = cls_inc(cx.p[j]);
        rec(cx, en, j + 1, cnt + 1, s + cx.w[j], syn ^ cx.r[j], m2, n1 + d1);
        en.stack.pop();
        j += 1;
    }
}

fn cls_inc(p: u64) -> u32 {
    (if p % 4 == 1 { 1 } else { 0 }) + (if p % 8 == 3 || p % 8 == 5 { 1 << 16 } else { 0 })
}

fn enumerate(cx: &Cx, en: &mut En) {
    let nf = cx.nf;
    let mut syn = 0u128;
    let mut mask = 0u128;
    let mut n1 = 0u32;
    for j in 0..nf { syn ^= cx.r[j]; if j >= 1 && j < 128 { mask |= 1u128 << j; } n1 += cls_inc(cx.p[j]); }
    rec(cx, en, nf, nf, cx.pre[nf], syn, mask, n1);
}

// odd primes in [lo, hi), lo >= 3; base must contain the primes up to sqrt(hi)
fn seg_primes(lo: u64, hi: u64, base: &[u64], buf: &mut Vec<u8>, out: &mut Vec<u64>) {
    out.clear();
    let lo = lo | 1;
    if hi <= lo { return; }
    let len = ((hi - lo + 1) / 2) as usize;
    buf.clear();
    buf.resize(len, 1);
    for &q in base {
        if q == 2 { continue; }
        if q * q >= hi { break; }
        let mut s = ((lo + q - 1) / q) * q;
        if s < q * q { s = q * q; }
        if s % 2 == 0 { s += q; }
        let mut x = ((s - lo) / 2) as usize;
        let qq = q as usize;
        while x < len { buf[x] = 0; x += qq; }
    }
    for i in 0..len { if buf[i] != 0 { out.push(lo + 2 * i as u64); } }
}

struct Tab {
    off: Vec<u32>,
    ent: Vec<u32>,
    vp: Vec<u32>,
    bits: Vec<u64>,
    nbk: u32,
    nbit: u32,
    vlo: u64,
}

fn build(cx: &Cx, vlo: u64, vp: Vec<u32>) -> Tab {
    let n = vp.len();
    let mut nbk = 8u32;
    while (1usize << nbk) < n && nbk < 24 { nbk += 1; }
    let ex: u32 = env::var("NBX").ok().and_then(|s| s.parse().ok()).unwrap_or(5);
    let nbit = (nbk + ex).min(30);
    let nb = 1usize << nbk;
    let mut off = vec![0u32; nb + 1];
    let mut bits = vec![0u64; 1usize << (nbit - 6)];
    for &d in &vp {
        let h = cx.fkey(vlo + d as u64).wrapping_mul(C64);
        off[(h >> (64 - nbk)) as usize] += 1;
        let bi = (h >> (64 - nbit)) as usize;
        bits[bi >> 6] |= 1u64 << (bi & 63);
    }
    for b in 1..nb { off[b] += off[b - 1]; }
    off[nb] = n as u32;
    let mut ent = vec![0u32; n];
    for idx in (0..n).rev() {
        let h = cx.fkey(vlo + vp[idx] as u64).wrapping_mul(C64);
        let b = (h >> (64 - nbk)) as usize;
        let fp = ((h >> (64 - nbk - 8)) & 0xFF) as u32;
        off[b] -= 1;
        ent[off[b] as usize] = (fp << 24) | idx as u32;
    }
    Tab { off, ent, vp, bits, nbk, nbit, vlo }
}

// ---- phase C table: all primes of one bucket, sorted by rest = key >> b = (chunk | fine) ----
struct Tab2 {
    n: usize,
    c: u32,     // chunk bits
    fb: u32,    // fine bits (<= 32)
    s: u32,     // sub-bucket bits (of fine)
    t: u32,     // bitset bits (of fine)
    off: Vec<u32>,
    vf: Vec<u32>,
    vlo: Vec<u32>,
    vhi: Vec<u8>,
    bits: Vec<u64>,
}

fn build2(cx: &Cx, b: u32, nbx: u32, tlo: &[u32], thi: &[u8]) -> Tab2 {
    let n = tlo.len();
    let rb = cx.nk as u32 - b; // bits of rest
    let mut ln = 1u32;
    while (1usize << ln) < n.max(2) { ln += 1; }
    let cl: u32 = env::var("CL").ok().and_then(|s| s.parse().ok()).unwrap_or(16); // log2 of the v's per chunk
    let mut c = if ln > cl { ln - cl } else { 0 };
    if rb > 32 && c < rb - 32 { c = rb - 32; }
    if c > rb - 1 { c = rb - 1; }
    let fb = rb - c;
    let s = (if ln > c { ln - c } else { 0 }).min(fb);
    let t = (s + nbx).min(fb).max(1);
    let nb = 1usize << (c + s);
    let mut off = vec![0u32; nb + 1];
    let mut bits = vec![0u64; ((1usize << (c + t)) + 63) / 64];
    let val = |k: usize| tlo[k] as u64 | ((thi[k] as u64) << 32);
    for k in 0..n {
        let rest = cx.fkey(val(k)) >> b;
        off[(rest >> (fb - s)) as usize] += 1;
        let bi = (rest >> (fb - t)) as usize;
        bits[bi >> 6] |= 1u64 << (bi & 63);
    }
    for k in 1..nb { off[k] += off[k - 1]; }
    off[nb] = n as u32;
    let (mut vf, mut vlo, mut vhi) = (vec![0u32; n], vec![0u32; n], vec![0u8; n]);
    let fm: u64 = if fb == 32 { 0xFFFF_FFFF } else { (1u64 << fb) - 1 };
    for k in (0..n).rev() {
        let rest = cx.fkey(val(k)) >> b;
        let bk = (rest >> (fb - s)) as usize;
        off[bk] -= 1;
        let e = off[bk] as usize;
        vf[e] = (rest & fm) as u32;
        vlo[e] = tlo[k];
        vhi[e] = thi[k];
    }
    Tab2 { n, c, fb, s, t, off, vf, vlo, vhi, bits }
}

struct WL {
    krest: u64,
    ucap: u64,
    wi: u32,
}

#[derive(Default)]
struct St {
    probes: u64,
    bithits: u64,
    fpass: u64,
    keyhits: u64,
    f128: u64,
    full: u64,
    qalive: u64,
    qkill: u64,
    plants: Vec<(u64, u64, u64)>,
    plantfound: Vec<bool>,
    samp: u64,
    sampn: u64,
    mutkey: i32,
    dropcls: i32,
    tprobe: f64,
    tprobes: u64,
}

fn full_check(list: &[u64]) -> (bool, usize) {
    let mut bad = 0usize;
    for &l in list {
        if l == 2 { continue; }
        let mut prod: u64 = 1;
        for &x in list { if x != l { prod = ((prod as u128 * (x % l) as u128) % l as u128) as u64; } }
        let (mut b, mut e, mut r) = (prod % l, (l - 1) / 2, 1u64);
        while e > 0 {
            if e & 1 == 1 { r = ((r as u128 * b as u128) % l as u128) as u64; }
            b = ((b as u128 * b as u128) % l as u128) as u64;
            e >>= 1;
        }
        if r != 1 { bad += 1; }
    }
    (bad == 0, bad)
}

// (Q) necessary test mod 16: N'+2N and N'-2N must both be squares mod 16 (squares mod 16: 0,1,4,9)
fn q_mod16(list: &[u64]) -> bool {
    let mut n: u64 = 1;
    for &x in list { n = (n * (x % 16)) % 16; }
    let mut d: u64 = 0;
    for (k, _) in list.iter().enumerate() {
        let mut t: u64 = 1;
        for (m, &x) in list.iter().enumerate() { if m != k { t = (t * (x % 16)) % 16; } }
        d = (d + t) % 16;
    }
    let a = (d + 2 * n) % 16;
    let b = (d + 16 - (2 * n) % 16) % 16;
    let sq = |z: u64| z == 0 || z == 1 || z == 4 || z == 9;
    sq(a) && sq(b)
}

fn wlist(cx: &Cx, w: &Wr) -> Vec<u64> {
    let mut l: Vec<u64> = (0..cx.nf).map(|j| cx.p[j]).collect();
    for k in 0..w.ne as usize { l.push(cx.p[w.ext[k] as usize]); }
    l
}

fn handle(cx: &Cx, st: &mut St, w: &Wr, u: u64, v: u64) {
    st.keyhits += 1;
    let mut pass = true;
    for c in (cx.nk + 1)..128 {
        if (w.mask >> c) & 1 == 1 {
            let b = cx.nrb(u, c) ^ cx.nrb(v, c);
            if b != ((w.syn >> c) & 1) as u64 { pass = false; break; }
        }
    }
    if st.sampn < st.samp {
        st.sampn += 1;
        println!("KH leaf={} W={:?} u={} v={} maskpass={}", w.leaf, wlist(cx, w), u, v, pass as u8);
    }
    if !pass { return; }
    if !w.sup {
        let wu = (1u128 << SB) / u as u128;
        let need = if wu > w.g { 0 } else { w.g - wu };
        let wv = (1u128 << SB) / v as u128;
        if need != 0 && wv <= need { return; }
    }
    st.f128 += 1;
    for (k, pl) in st.plants.iter().enumerate() {
        if pl.0 == w.leaf && pl.1 == u && pl.2 == v { st.plantfound[k] = true; }
    }
    let mut list = wlist(cx, w);
    list.push(u);
    list.push(v);
    let (ok, bad) = full_check(&list);
    println!("F128 full={} bad={} U={:?}", ok as u8, bad, list);
    println!("HIT leaf={} u={} v={}", w.leaf, u, v);
    if ok {
        st.full += 1;
        let q = q_mod16(&list);
        if q { st.qalive += 1; }
        println!("FULL leaf={} u={} v={} Qmod16={}", w.leaf, u, v, if q { "alive-needs-exact-GP" } else { "killed" });
        // certificate of non-squareness: a prime q not in U modulo which N'+2N or N'-2N is a non-residue (rigorous kill of (Q))
        let pw = |mut b: u64, mut e: u64, m: u64| -> u64 { let mut r = 1u64; b %= m; while e > 0 { if e & 1 == 1 { r = r * b % m; } b = b * b % m; e >>= 1; } r };
        let mut wit = 0u64;
        for &qq in cx.p.iter().skip(1).take(400) {
            if list.contains(&qq) { continue; }
            let (mut n, mut s) = (1u64, 0u64);
            for &xx in &list { n = n * (xx % qq) % qq; s = (s + pw(xx % qq, qq - 2, qq)) % qq; }
            let d = n * s % qq;
            let (a1, a2) = ((d + 2 * n) % qq, (d + 2 * qq * qq - 2 * n) % qq);
            if (a1 != 0 && pw(a1, (qq - 1) / 2, qq) != 1) || (a2 != 0 && pw(a2, (qq - 1) / 2, qq) != 1) { wit = qq; break; }
        }
        if wit != 0 { st.qkill += 1; }
        println!("QCERT leaf={} u={} v={} {}", w.leaf, u, v, if wit != 0 { format!("N'+2N or N'-2N is a non-residue mod {} : not a solution", wit) } else { "NO WITNESS below 2750: needs exact GP".to_string() });
    }
}

fn mr(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] { if n % p == 0 { return n == p; } }
    let (mut d, mut s) = (n - 1, 0);
    while d % 2 == 0 { d /= 2; s += 1; }
    let pm = |mut b: u64, mut e: u64| -> u64 { let mut r = 1u64; while e > 0 { if e & 1 == 1 { r = (r as u128 * b as u128 % n as u128) as u64; } b = (b as u128 * b as u128 % n as u128) as u64; e >>= 1; } r };
    'o: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = pm(a, d);
        if x == 1 || x == n - 1 { continue; }
        for _ in 1..s { x = (x as u128 * x as u128 % n as u128) as u64; if x == n - 1 { continue 'o; } }
        return false;
    }
    true
}

fn opt(a: &[String], k: &str, d: i64) -> i64 {
    for s in a { if let Some(r) = s.strip_prefix(&format!("{}=", k)) { return r.parse().unwrap(); } }
    d
}

#[inline]
fn cls8(x: u64) -> usize { ((x >> 1) & 3) as usize } // 1,3,5,7 mod 8 -> 0,1,2,3

// class law: may u (class cu) and v (class cv) complete a W of type ty?   m4: (Mod4), m8: (Mod8)
fn allowed(ty: usize, cu: usize, cv: usize, m4: bool, m8: bool, flip8: bool) -> bool {
    let n1 = ty & 3;
    let w8 = (ty >> 2) & 1;
    let a1 = (cu % 2 == 0) as usize + (cv % 2 == 0) as usize; // number of u,v = 1 mod 4
    if m4 && (n1 + a1) % 4 != 2 { return false; }
    if m8 {
        let t = (60 + 8 - n1 - a1) % 4; // t = (58 - n1(W)) + (2 - a1) mod 4 : primes = 3 mod 4 in U
        let ct2 = (t == 2 || t == 3) as usize; // C(t,2) mod 2
        let s = w8 + (cu == 1 || cu == 2) as usize + (cv == 1 || cv == 2) as usize + flip8 as usize;
        if s % 2 != ct2 { return false; }
    }
    true
}

const WM: u64 = 840;
const SEGK: u64 = 1 << 17;

// sieve of the progression a + 840 k (gcd(a,840)=1), k = 0..kt-1, by the primes q >= 11 (bq), multiples >= q^2 only
struct Ap {
    a: u64,
    kt: u64,
    lo: u64,
    nxt: Vec<u32>,
}

fn ap_new(a: u64, x: u64, bq: &[u64], minv: &[u64]) -> Ap {
    let kt = if x >= a { (x - a) / WM + 1 } else { 0 };
    let mut nxt = Vec::with_capacity(bq.len());
    for (j, &q) in bq.iter().enumerate() {
        let k0 = ((q - a % q) % q * minv[j]) % q; // a + 840 k0 = 0 mod q
        let n0 = a + WM * k0;
        let k = if n0 >= q * q { k0 } else { k0 + ((q * q - n0 + WM * q - 1) / (WM * q)) * q };
        nxt.push(k.min(u32::MAX as u64) as u32);
    }
    Ap { a, kt, lo: 0, nxt }
}

// next segment: out = the k with a + 840 k not divisible by any q in bq below its square root (and >= 11^2 handled by caller's start)
fn ap_next(ap: &mut Ap, bq: &[u64], buf: &mut Vec<u8>, out: &mut Vec<u32>) -> bool {
    out.clear();
    if ap.lo >= ap.kt { return false; }
    let len = (ap.kt - ap.lo).min(SEGK) as usize;
    buf.clear();
    buf.resize(len, 1);
    let (lo, hi) = (ap.lo, ap.lo + len as u64);
    for j in 0..bq.len() {
        let x = ap.nxt[j] as u64;
        if x < hi {
            let q = bq[j] as usize;
            let mut idx = (x - lo) as usize;
            while idx < len { buf[idx] = 0; idx += q; }
            ap.nxt[j] = (lo + idx as u64) as u32;
        }
    }
    for idx in 0..len { if buf[idx] != 0 { out.push((lo + idx as u64) as u32); } }
    ap.lo = hi;
    true
}

struct Batch {
    a: u64,
    lo: u64,
    gid: Vec<u32>,
    rf: Vec<u32>,
    ro: Vec<u32>,
    goff: Vec<u32>,
    sf: Vec<u32>,
    so: Vec<u32>,
    cand: Vec<u32>,
}

// one batch of u's against the table of pass i
#[allow(clippy::too_many_arguments)]
// bucket id = wp*h + hh : wp = (class mod 8)*8 + (key bits 0..2, i.e. the residue mod 840), hh = key bits 3..b-1, h = 2^(b-3);
// class = id / nb, coarse key bits = ((id/h)&7) | ((id%h)<<3).  All u of a batch lie in one progression a mod 840 (wp = wpu).
fn flush(cx: &Cx, st: &mut St, ws: &[Wr], lists: &[Vec<WL>], al: &[bool], tab: &Tab2, bt: &mut Batch, i: usize, wpu: usize, nb: usize) {
    let n = bt.gid.len();
    if n == 0 { return; }
    let c = tab.c;
    let h = nb / 8;
    let ng = h << c;
    bt.goff.clear();
    bt.goff.resize(ng + 1, 0);
    for &g in &bt.gid { bt.goff[g as usize + 1] += 1; }
    for g in 0..ng { bt.goff[g + 1] += bt.goff[g]; }
    bt.sf.resize(n, 0);
    bt.so.resize(n, 0);
    for k in (0..n).rev() {
        let g = bt.gid[k] as usize + 1;
        bt.goff[g] -= 1;
        let e = bt.goff[g] as usize;
        bt.sf[e] = bt.rf[k];
        bt.so[e] = bt.ro[k];
    }
    // now goff[g+1] = start of group g  (shifted by one); group g = goff[g+1] .. goff[g+2] ; fix: rebuild plain starts
    for g in 0..ng { bt.goff[g] = bt.goff[g + 1]; }
    bt.goff[ng] = n as u32;
    if bt.cand.len() < n + 1 { bt.cand.resize(n + 1, 0); }
    let (cv, bv) = (i / nb, ((i / h) & 7) | ((i % h) << 3));
    let (fb, s, t) = (tab.fb, tab.s, tab.t);
    let fm: u64 = if fb == 32 { 0xFFFF_FFFF } else { (1u64 << fb) - 1 };
    let sht = fb - t;
    assert!(sht < 32);
    let bits = tab.bits.as_ptr();
    let candp = bt.cand.as_mut_ptr();
    let t1 = Instant::now();
    let p0 = st.probes;
    for jv in 0..(1usize << c) {
        let base = (jv as u64) << t;
        for hh in 0..h {
            let idu = wpu * h + hh;
            if idu > i { break; }
            let (cu, gu) = (idu / nb, ((idu / h) & 7) | ((idu % h) << 3));
            for ty in 0..8usize {
                if !al[(ty * 4 + cu) * 4 + cv] { continue; }
                for wl in &lists[ty * nb + (gu ^ bv)] {
                    let kc = (wl.krest >> fb) as usize;
                    let kf = (wl.krest & fm) as u32;
                    let g = (hh << c) | (jv ^ kc);
                    let (g0, g1) = (bt.goff[g] as usize, bt.goff[g + 1] as usize);
                    if g0 == g1 { continue; }
                    let mut nc = 0usize;
                    unsafe {
                        for k in g0..g1 {
                            let x = *bt.sf.get_unchecked(k) ^ kf;
                            let bi = base | (x >> sht) as u64;
                            let wd = *bits.add((bi >> 6) as usize);
                            *candp.add(nc) = k as u32;
                            nc += ((wd >> (bi & 63)) & 1) as usize;
                        }
                    }
                    st.probes += (g1 - g0) as u64;
                    st.bithits += nc as u64;
                    for ci in 0..nc {
                        let k = bt.cand[ci] as usize;
                        let x = bt.sf[k] ^ kf;
                        let sidx = ((jv as u64) << s | (x as u64 >> (fb - s))) as usize;
                        for e in tab.off[sidx] as usize..tab.off[sidx + 1] as usize {
                            st.fpass += 1;
                            if tab.vf[e] != x { continue; }
                            let u = bt.a + WM * bt.so[k] as u64;
                            let v = tab.vlo[e] as u64 | ((tab.vhi[e] as u64) << 32);
                            if idu == i && u >= v { continue; } // same bucket: each pair is met twice
                            let (a, b) = if u < v { (u, v) } else { (v, u) };
                            let w = &ws[wl.wi as usize];
                            if a < w.umin || a > w.ucap { continue; }
                            handle(cx, st, w, a, b);
                        }
                    }
                }
            }
        }
    }
    st.tprobe += t1.elapsed().as_secs_f64();
    st.tprobes += st.probes - p0;
    bt.gid.clear();
    bt.rf.clear();
    bt.ro.clear();
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode = a[1].clone();
    let x: u64 = a[2].parse().unwrap();
    let fb: u64 = a[3].parse().unwrap();
    let modf: u32 = a[4].parse().unwrap();
    let (mod4, mod8) = (modf & 1 == 1, modf & 2 == 2);
    let t0 = Instant::now();
    // small primes
    let lim = 1_100_000usize;
    let mut comp = vec![false; lim + 1];
    let mut base: Vec<u64> = Vec::new();
    for n in 2..=lim { if !comp[n] { base.push(n as u64); let mut m = n * n; while m <= lim { comp[m] = true; m += n; } } }
    drop(comp);
    assert!(x <= 1_000_000_000_000 && (lim as u64) * (lim as u64) > x);
    let p: Vec<u64> = base.iter().cloned().take_while(|&q| q <= 100_000).collect();
    let scale: u128 = 1u128 << SB;
    let w: Vec<u128> = p.iter().take(PRE + 2).map(|&q| scale / q as u128).collect();
    let mut pre = vec![0u128; PRE + 1];
    for k in 0..PRE { pre[k + 1] = pre[k] + w[k]; }
    let mut noff = vec![0usize; 128];
    let mut nr: Vec<u8> = Vec::new();
    for c in 1..128usize {
        let q = p[c] as usize;
        noff[c] = nr.len();
        let mut qr = vec![false; q];
        for z in 1..q { qr[(z * z) % q] = true; }
        for m in 0..q { nr.push(if m != 0 && !qr[m] { 1 } else { 0 }); }
    }
    let mut cx = Cx { p, w, pre, r: vec![0u128; PRE], noff, nr, nf: 0, nk: 0, two: 2 * scale, gm: Vec::new(), goff: Vec::new(), gsh: Vec::new(), gtab: Vec::new() };
    cx.nf = cx.p.iter().take_while(|&&q| q <= fb).count();
    cx.nk = cx.nf - 1;
    for i in 0..PRE { cx.r[i] = cx.rvec(cx.p[i]); }
    assert!(cx.nk <= 63);
    cx.mkgroups();
    {
        // self-test of the fast key against the reference key
        let mut z = 0x1234_5678_9ABC_DEFu64;
        for k in 0..200_000u64 {
            z ^= z << 13; z ^= z >> 7; z ^= z << 17;
            let y = if k % 2 == 0 { z % 1_000_000_000_000 } else { z % 4_000_000_000 } | 1;
            assert!(cx.key(y) == cx.fkey(y), "fast key mismatch at {}", y);
        }
    }
    let census = mode == "census";
    let (sh, nsh): (u64, u64) = if census { (0, 1) } else { (a[5].parse().unwrap(), a[6].parse().unwrap()) };
    let cap = opt(&a, "cap", 16_000_000) as usize;
    let nplant = opt(&a, "plant", 0);
    let seed = opt(&a, "seed", 1) as u64;
    let mut en = En { nsh, sh, mod4, store: !census, x, leaves: 0, nsup: 0, supcls: [0; 4], subcnt: 0, hist: [0; 20], est: [0.0; 3],
        out: Vec::new(), stack: Vec::new(), maxw: opt(&a, "maxw", 6_000_000) as usize, deadsup: 0,
        stream: false, collect: mode != "runs", tabs: Vec::new(), lowu: [Vec::new(), Vec::new()], lowk: [Vec::new(), Vec::new()], st: St::default(), cand: Vec::new(), findw: Vec::new() };
    for s in &a {
        if let Some(r) = s.strip_prefix("findw=") {
            en.findw = r.split(',').map(|t| { let q: u64 = t.parse().unwrap(); cx.p.iter().position(|&z| z == q).unwrap() as u16 }).collect();
        }
    }
    enumerate(&cx, &mut en);
    println!("enumeration F={} nf={} nk={} X={} mod4={} mod8={} leaves={} supercritical={} (n1 mod4 = 0,1,2,3: {:?}) dead_by_mod4={} subcritical={} stored={} t={:.1}s",
        fb, cx.nf, cx.nk, x, mod4 as u8, mod8 as u8, en.leaves, en.nsup, en.supcls, en.deadsup, en.subcnt, en.out.len(), t0.elapsed().as_secs_f64());
    if census {
        println!("subcritical by floor(log10(ucap)) (19 = unbounded): {:?}", en.hist);
        return;
    }
    let mut ws = std::mem::take(&mut en.out);
    ws.sort_by(|a, b| b.ucap.cmp(&a.ucap));
    let mut st = St { samp: opt(&a, "samp", 0) as u64, mutkey: opt(&a, "mutkey", -1) as i32, dropcls: opt(&a, "dropcls", -1) as i32, ..St::default() };
    let rssmax = opt(&a, "rssmax", 1000) as f64;
    let nkm: u64 = (1u64 << cx.nk) - 1;
    let nkt = opt(&a, "keytest", 0);
    if nkt > 0 && !ws.is_empty() {
        let mut rng = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
        let mut nx = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
        for _ in 0..nkt {
            let wr = &ws[(nx() % ws.len() as u64) as usize];
            let mut rp = || { let mut c = (wr.umin + nx() % (x - wr.umin)) | 1; while !mr(c) { c += 2; } c };
            let (u, v) = (rp(), rp());
            let kap = (wr.syn >> 1) as u64 & nkm;
            println!("KT W={:?} u={} v={} kap={} xor={}", wlist(&cx, wr), u, v, kap, kap ^ cx.fkey(u) ^ cx.fkey(v));
        }
    }
    let mut buf: Vec<u8> = Vec::new();
    let mut seg: Vec<u64> = Vec::new();

    if mode == "runc" {
        // ---------------- phase C : bucketed single-pass join over the stored W ----------------
        let mut b: u32 = 3;
        let vcap = opt(&a, "vcap", 16_000_000) as f64;
        while pif(x as f64) / (4.0 * (1u64 << b) as f64) > vcap { b += 1; }
        let b = opt(&a, "b", b as i64) as u32;
        assert!(b >= 3 && (b as usize) < cx.nk && b <= 12 && cx.nf >= 4);
        let nb = 1usize << b;
        let h = nb / 8;
        let npass = 4 * nb;
        let bm = nb as u64 - 1;
        let nbx = opt(&a, "nbx", 6) as u32;
        let (psh, npsh) = (opt(&a, "psh", 0) as usize, opt(&a, "npsh", 1) as usize);
        let pshard = |i: usize| if (i / npsh) % 2 == 0 { i % npsh } else { npsh - 1 - i % npsh };
        // wheel 840: wp(a) = (class of a mod 8)*8 + (non-residue bits of a mod 3, 5, 7) for gcd(a,840)=1
        let mut aps: Vec<Vec<u64>> = (0..32).map(|_| Vec::new()).collect();
        let mut wpof = vec![255u8; WM as usize];
        for r in 1..WM {
            if r % 2 == 0 || r % 3 == 0 || r % 5 == 0 || r % 7 == 0 { continue; }
            let wp = cls8(r) * 8 + (cx.nrb(r, 1) | cx.nrb(r, 2) << 1 | cx.nrb(r, 3) << 2) as usize;
            wpof[r as usize] = wp as u8;
            aps[wp].push(r);
        }
        for wp in 0..32 { assert!(aps[wp].len() == 6); }
        let hm = h as u64 - 1;
        let idof = |q: u64| -> usize { wpof[(q % WM) as usize] as usize * h + ((cx.fkey(q) >> 3) & hm) as usize };
        let bq: Vec<u64> = base.iter().cloned().filter(|&q| q >= 11 && q * q <= x).collect();
        let minv: Vec<u64> = bq.iter().map(|&q| { let (mut r, mut bb, mut e) = (1u64, WM % q, q - 2); while e > 0 { if e & 1 == 1 { r = r * bb % q; } bb = bb * bb % q; e >>= 1; } r }).collect();
        // planting: the syndrome of a random supercritical stored W is replaced by r(u)+r(v), classes obeying the true laws
        if nplant > 0 {
            let mut rng = seed.wrapping_mul(0x2545F4914F6CDD1D) | 1;
            let mut nx = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
            let sups: Vec<usize> = (0..ws.len()).filter(|&k| ws[k].sup).collect();
            let pmin = opt(&a, "plantmin", 0) as u64;
            let mut done = 0;
            while done < nplant && !sups.is_empty() {
                let k = sups[(nx() % sups.len() as u64) as usize];
                if st.plants.iter().any(|q| q.0 == ws[k].leaf) { continue; }
                let lo = ws[k].umin.max(pmin);
                let mut rp = |lo: u64, hi: u64| { let mut c = (lo + nx() % (hi - lo)) | 1; while !mr(c) { c += 2; } c };
                let u = rp(lo, x / 2);
                let v = rp(u + 1, x - 1000);
                if v <= u || v > x { continue; }
                if !allowed(ws[k].ty as usize, cls8(u), cls8(v), mod4, mod8, false) { continue; }
                let pid = idof(u).max(idof(v));
                if pid as i64 > opt(&a, "plantmaxpass", npass as i64) { continue; }
                ws[k].syn = cx.rvec(u) ^ cx.rvec(v);
                st.plants.push((ws[k].leaf, u, v));
                st.plantfound.push(false);
                println!("PLANT leaf={} u={} v={} (mod 8: {},{}) pass={} inshard={}", ws[k].leaf, u, v, u % 8, v % 8, pid, (pshard(pid) == psh) as u8);
                done += 1;
            }
        }
        let flip8 = opt(&a, "mut8", 0) == 1;
        let mut al = vec![false; 8 * 16];
        for ty in 0..8 { for cu in 0..4 { for cv in 0..4 { al[(ty * 4 + cu) * 4 + cv] = allowed(ty, cu, cv, mod4, mod8, flip8); } } }
        let mut lists: Vec<Vec<WL>> = (0..8 * nb).map(|_| Vec::new()).collect();
        for (wi, wr) in ws.iter().enumerate() {
            let mut kap = (wr.syn >> 1) as u64 & nkm;
            if st.mutkey >= 0 { kap ^= 1u64 << st.mutkey; }
            lists[wr.ty as usize * nb + (kap & bm) as usize].push(WL { krest: kap >> b, ucap: wr.ucap, wi: wi as u32 });
        }
        let mut mine: Vec<usize> = (0..npass).filter(|&i| pshard(i) == psh).collect();
        if opt(&a, "onlyplant", 0) == 1 {
            // test mode: run exactly the passes that must find the planted pairs
            mine = st.plants.iter().map(|pl| idof(pl.1).max(idof(pl.2))).collect();
            mine.sort();
            mine.dedup();
        }
        println!("phaseC b={} npass={} passes_in_shard={} W_stored={} nbx={}", b, npass, mine.len(), ws.len(), nbx);
        let start = cx.p[cx.nf];
        let nest = (pif(x as f64) / npass as f64 * 1.08) as usize + 100_000;
        let (mut tlo, mut thi): (Vec<u32>, Vec<u8>) = (Vec::new(), Vec::new());
        let mut bt = Batch { a: 0, lo: 0, gid: Vec::new(), rf: Vec::new(), ro: Vec::new(), goff: Vec::new(), sf: Vec::new(), so: Vec::new(), cand: Vec::new() };
        let (mut maxpeak, mut tgen, mut nprimes, mut vtot) = (0.0f64, 0.0f64, 0u64, 0u64);
        let mut ks: Vec<u32> = Vec::new();
        for (pi, &i) in mine.iter().enumerate() {
            let (wpi, hi_) = (i / h, (i % h) as u64);
            let tpass = Instant::now();
            // the table: all primes v in [start, X] with id(v) = i  (6 progressions mod 840, then the bits 3..b-1)
            tlo.reserve_exact(nest); thi.reserve_exact(nest);
            for &ar in &aps[wpi] {
                let mut ap = ap_new(ar, x, &bq, &minv);
                while ap_next(&mut ap, &bq, &mut buf, &mut ks) {
                    for &k in &ks {
                        let q = ar + WM * k as u64;
                        if q < start { continue; }
                        if h > 1 && (cx.fkey(q) >> 3) & hm != hi_ { continue; }
                        tlo.push(q as u32); thi.push((q >> 32) as u8);
                    }
                }
            }
            let tab = build2(&cx, b, nbx, &tlo, &thi);
            vtot += tab.n as u64;
            tlo = Vec::new(); thi = Vec::new();
            let rs = maxrss_mb();
            if rs > maxpeak { maxpeak = rs; }
            if rs > rssmax { eprintln!("RSS guard: {:.0} MB > {:.0} MB, abort", rs, rssmax); std::process::exit(3); }
            let noprobe = st.dropcls >= 0 && (i / nb) % 2 == st.dropcls as usize;
            let nu = ((256usize * h) << tab.c).clamp(1 << 19, 1 << 22);
            let (c, fbits) = (tab.c, tab.fb);
            let fm: u64 = if fbits == 32 { 0xFFFF_FFFF } else { (1u64 << fbits) - 1 };
            let tp0 = st.tprobe;
            // the u's: all primes in [start, X] with id(u) <= i, one progression mod 840 at a time
            for wpu in 0..=wpi {
                if noprobe { break; }
                for &ar in &aps[wpu] {
                    let mut ap = ap_new(ar, x, &bq, &minv);
                    bt.a = ar;
                    while ap_next(&mut ap, &bq, &mut buf, &mut ks) {
                        for &k in &ks {
                            let q = ar + WM * k as u64;
                            if q < start { continue; }
                            let key = cx.fkey(q);
                            let hh = (key >> 3) & hm;
                            if wpu == wpi && hh > hi_ { continue; }
                            if bt.gid.is_empty() { bt.lo = q; }
                            let rest = key >> b;
                            bt.gid.push(((hh << c) | (rest >> fbits)) as u32);
                            bt.rf.push((rest & fm) as u32);
                            bt.ro.push(k);
                        }
                        if bt.gid.len() >= nu {
                            nprimes += bt.gid.len() as u64;
                            flush(&cx, &mut st, &ws, &lists, &al, &tab, &mut bt, i, wpu, nb);
                        }
                    }
                    nprimes += bt.gid.len() as u64;
                    flush(&cx, &mut st, &ws, &lists, &al, &tab, &mut bt, i, wpu, nb);
                }
            }
            let tpa = tpass.elapsed().as_secs_f64();
            tgen += tpa - (st.tprobe - tp0);
            eprintln!("pass {} ({} of {}) v={} c={} fb={} s={} t={} probes={} bithits={} keyhits={} f128={} rss={:.0}MB tpass={:.1}s (probe {:.1}s) t={:.0}s",
                i, pi + 1, mine.len(), tab.n, tab.c, tab.fb, tab.s, tab.t, st.probes, st.bithits, st.keyhits, st.f128, rs, tpa, st.tprobe - tp0, t0.elapsed().as_secs_f64());
        }
        if nplant > 0 {
            let nf = st.plantfound.iter().filter(|&&q| q).count();
            println!("PLANTED {} FOUND {} (mutkey={} mut8={} dropcls={})", st.plants.len(), nf, st.mutkey, flip8 as u8, st.dropcls);
            for (k, pl) in st.plants.iter().enumerate() { println!("  plant leaf={} u={} v={} found={}", pl.0, pl.1, pl.2, st.plantfound[k]); }
        }
        println!("DONE phaseC X={} F={} mod4={} mod8={} wshard={}/{} pshard={}/{} b={} W_stored={} vtotal={} uprimes_streamed={} probes={} bithits={} fpass={} keyhits={} f128={} full={} qalive={} tprobe={:.1}s ns/probe={:.3} tgen={:.1}s ns/streamed_prime={:.1} maxrss={:.0}MB t={:.1}s",
            x, fb, mod4 as u8, mod8 as u8, sh, nsh, psh, npsh, b, ws.len(), vtot, nprimes, st.probes, st.bithits, st.fpass, st.keyhits, st.f128, st.full, st.qalive,
            st.tprobe, st.tprobe * 1e9 / (st.tprobes.max(1) as f64), tgen, tgen * 1e9 / (nprimes.max(1) as f64), maxpeak.max(maxrss_mb()), t0.elapsed().as_secs_f64());
        return;
    }

    // ---------------- modes runs (phase S: streamed W only) and old (hgtA: streamed + stored, blocked join) ----------------
    if nplant > 0 {
        let mut rng = seed.wrapping_mul(0x2545F4914F6CDD1D) | 1;
        let mut nx = || { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng };
        let sups: Vec<usize> = (0..ws.len()).filter(|&k| ws[k].sup).collect();
        let mut done = 0;
        while done < nplant && !sups.is_empty() {
            let k = sups[(nx() % sups.len() as u64) as usize];
            if st.plants.iter().any(|q| q.0 == ws[k].leaf) { continue; }
            let pat = ws[k].pat;
            let bitsl: Vec<u32> = (0..4).filter(|b| (pat >> b) & 1 == 1).collect();
            let b = bitsl[(nx() % bitsl.len() as u64) as usize];
            let (cu, cv) = ((b >> 1) as u64, (b & 1) as u64);
            let lo = ws[k].umin;
            let pick = |nx: &mut dyn FnMut() -> u64, lo: u64, hi: u64, cls: u64| -> u64 {
                loop {
                    let c = lo + nx() % (hi - lo);
                    let mut c = c | 1;
                    while c % 4 != (if cls == 0 { 1 } else { 3 }) { c += 2; }
                    while !mr(c) { c += 4; }
                    if c <= hi { return c; }
                }
            };
            let u = pick(&mut nx, lo, x / 2, cu);
            let v = pick(&mut nx, u + 1, x, cv);
            if v <= u { continue; }
            ws[k].syn = cx.rvec(u) ^ cx.rvec(v);
            st.plants.push((ws[k].leaf, u, v));
            st.plantfound.push(false);
            println!("PLANT leaf={} u={} v={} classes(u,v)=({},{})", ws[k].leaf, u, v, if cu == 0 { 1 } else { 3 }, if cv == 0 { 1 } else { 3 });
            done += 1;
        }
    }
    let nostream = opt(&a, "nostream", 0) == 1;
    let (mut nblocks, mut start) = (0u64, cx.p[cx.nf]);
    let mut maxpeak = 0.0f64;
    {
        let mut lo = 3u64;
        while lo <= ULOW {
            let hi = (lo + SEG).min(ULOW + 1);
            seg_primes(lo, hi, &base, &mut buf, &mut seg);
            for &q in &seg {
                let cl = if q % 4 == 3 { 1 } else { 0 };
                en.lowu[cl].push(q);
                en.lowk[cl].push(cx.fkey(q));
            }
            lo = hi;
        }
    }
    en.collect = false;
    en.stream = true;
    let mut cand: Vec<u32> = Vec::new();
    while start <= x {
        let mut c: [Vec<u32>; 2] = [Vec::new(), Vec::new()];
        let mut lo = start;
        let mut vhi = x + 1;
        'blk: while lo <= x {
            let hi = (lo + SEG).min(x + 1);
            seg_primes(lo, hi, &base, &mut buf, &mut seg);
            for &q in &seg {
                let cl = if q % 4 == 3 { 1 } else { 0 };
                if c[cl].len() >= cap { vhi = q; break 'blk; }
                c[cl].push((q - start) as u32);
            }
            lo = hi;
        }
        let [c0, c1] = c;
        en.tabs = Vec::new();
        en.tabs = vec![build(&cx, start, c0), build(&cx, start, c1)];
        let rs = maxrss_mb();
        if rs > maxpeak { maxpeak = rs; }
        if rs > rssmax { eprintln!("RSS guard: {:.0} MB > {:.0} MB, abort", rs, rssmax); std::process::exit(3); }
        std::mem::swap(&mut en.st, &mut st);
        en.leaves = 0; en.nsup = 0; en.subcnt = 0; en.supcls = [0; 4]; en.deadsup = 0; en.hist = [0; 20];
        let ts = Instant::now();
        if !nostream { enumerate(&cx, &mut en); }
        let tstream = ts.elapsed().as_secs_f64();
        std::mem::swap(&mut en.st, &mut st);
        let p_stream = st.probes;
        let mut ulo = cx.p[cx.nf];
        while ulo < vhi && !ws.is_empty() {
            let uhi = (ulo + SEG).min(vhi);
            let mut uv: [Vec<u64>; 2] = [Vec::new(), Vec::new()];
            let mut uk: [Vec<u64>; 2] = [Vec::new(), Vec::new()];
            seg_primes(ulo, uhi, &base, &mut buf, &mut seg);
            for &q in &seg {
                let cl = if q % 4 == 3 { 1 } else { 0 };
                uv[cl].push(q);
                uk[cl].push(cx.fkey(q));
            }
            let nact = ws.partition_point(|wr| wr.ucap >= ulo);
            let t1 = Instant::now();
            let p0 = st.probes;
            for wi in 0..nact { probe_w(&cx, &en.tabs, &uv, &uk, &mut st, &ws[wi], &mut cand); }
            if st.probes - p0 > 0 { st.tprobe += t1.elapsed().as_secs_f64(); st.tprobes += st.probes - p0; }
            ulo = uhi;
        }
        nblocks += 1;
        eprintln!("block {} v in [{},{}) classes {}/{} probes={} (streamed so far {}, {:.0}s) keyhits={} f128={} rss={:.0}MB t={:.0}s", nblocks, start, vhi, en.tabs[0].vp.len(), en.tabs[1].vp.len(), st.probes, p_stream, tstream, st.keyhits, st.f128, rs, t0.elapsed().as_secs_f64());
        start = vhi;
    }
    if nplant > 0 {
        let nf = st.plantfound.iter().filter(|&&b| b).count();
        println!("PLANTED {} FOUND {} (mutkey={} dropcls={})", st.plants.len(), nf, st.mutkey, st.dropcls);
        for (k, pl) in st.plants.iter().enumerate() { println!("  plant leaf={} u={} v={} found={}", pl.0, pl.1, pl.2, st.plantfound[k]); }
    }
    println!("DONE mode={} X={} F={} mod4={} shard={}/{} cap={} W_stored={} blocks={} probes={} bithits={} fpass={} keyhits={} f128={} full={} qalive={} tprobe={:.1}s ns/probe(stored W only)={:.2} maxrss={:.0}MB t={:.1}s",
        mode, x, fb, mod4 as u8, sh, nsh, cap, ws.len(), nblocks, st.probes, st.bithits, st.fpass, st.keyhits, st.f128, st.full, st.qalive,
        st.tprobe, st.tprobe * 1e9 / (st.tprobes.max(1) as f64), maxpeak.max(maxrss_mb()), t0.elapsed().as_secs_f64());
}
