// k9 (2026-12-12): the side of exactly 9 primes.  Same mathematics as main.rs (Parts I, II, III), new algorithms:
//  * one pruned DFS over A = {2} u (7 odd primes <= 3000) serves Part I and Part II.  Pruning: the classify bound C
//    (main.rs, classify) is non-increasing along the DFS (a prime p > 281 adds ru(p) <= rl(t21[20-f]) and removes
//    the latter; same for T20), so a node is cut when no leaf below can satisfy XL^2 + E^2 <= C XH (with
//    XL >= XH - 16): h(t) = (t-16)^2 + E^2 - C t > 0 on the whole reachable XH range.  Leaves get exactly the old
//    tests (x in [0.92,1.09], classify).  Selftest T2 compares with main.rs enum_sets + classify.
//  * Part I kernel: frac(z0/M) = sum_q r_q c_q / q^2 (mod 1), in u64: F_q = floor(2^64 c_q / q^2), s = sum r_q F_q
//    (wrapping); the true value lies in [s, s + 2^21) ulps (sum of r_q < 39 * 167^2 < 2^21).  Kill iff that range
//    misses [0, 2^34] (frac > 2^-30).  Survivors: main.rs part1_exact (BigInt).
//  * Part II: each family W gives a superset interval of its window {x : x(S-x) < 1 <= (x+1/ZL)(S-x+2^-30)}
//    (f64 roots with rigorous slack 1e-13 on the discriminant, 1e-12 absolute pad, 2^12 ulps); all intervals go
//    into a static stabbing structure (elementary segments).  Each Part II leaf (classify uq) looks up its x and
//    runs the old exact window test, the subset test and int_ii (BigInt) on every family listed.
//  * Part III: Q = W \ A' has no tail, so for every p in A' (2 included) sigma(Q) = p (mod p^2) (F6 with P and Q
//    exchanged; p = 2: sigma(Q) = 2 mod 4).  For p1 = max A' this reads R_{p1}(W) = p1 + sigma(A' \ p1) (mod p1^2),
//    R_p(W) = sum_{w in W, w != p} w^{-1} mod p^2.  All (p, R_p(W), W) are indexed (sorted u64 keys); each A'
//    (classify l2) looks up its key, then: subset, old exact window test, the full cascade, int_iii (BigInt).
use super::*;

pub const NSH12: usize = 128;
pub const NSH3: usize = 16;
const SLACK: u128 = 16;
const THR64: u64 = 1u64 << 34; // 2^-30 in 2^-64 units
const ERR64: u64 = 1u64 << 21;

#[derive(Clone, Copy, Default)]
struct St {
    xl: u128,
    xh: u128,
    f21: usize,
    s21: u128,
    f20: usize,
    s20: u128,
    mask: u64,
}

fn hpos(t: u128, c: u128) -> bool {
    let a = if t > SLACK { t - SLACK } else { 0 };
    a * a + E * E > c * t
}
fn vtx(c: u128) -> u128 {
    SLACK + c / 2
}
fn too_big(t: u128, c: u128) -> bool {
    t > vtx(c) && hpos(t, c)
}
fn too_small(t: u128, c: u128) -> bool {
    t < vtx(c) && hpos(t, c)
}
fn dead(c: u128) -> bool {
    let v = vtx(c);
    hpos(v, c) && hpos(v + 1, c)
}

pub struct Fam {
    pub w: Vec<u64>,
    pub sl: u128,
    pub su: u128,
    pub sf: f64,
    pub bits: [u64; 7], // pool indices of the odd primes of W
    pub c3: u32,        // number of primes = 3 mod 4 in W
}
pub fn load_fams(path: &str) -> Vec<Fam> {
    let mut out = Vec::new();
    let pr = primes_upto(3000);
    let pool: Vec<u64> = pr.iter().cloned().filter(|&p| p != 2).collect();
    let mut pidx = vec![usize::MAX; 3001];
    for (i, &p) in pool.iter().enumerate() {
        pidx[p as usize] = i;
    }
    for l in std::fs::read_to_string(path).expect("family file").lines() {
        if l.starts_with('#') {
            continue;
        }
        let w: Vec<u64> = l.split(',').map(|x| x.trim().parse().unwrap()).collect();
        out.push(mkfam(w, &pidx));
    }
    out
}
fn mkfam(w: Vec<u64>, pidx: &[usize]) -> Fam {
    let (dw, nw) = dn(&w);
    let sl: u128 = (&nw * BigInt::from(E)).div_floor(&dw).to_u128().unwrap();
    let sf = nw.to_f64().unwrap() / dw.to_f64().unwrap();
    let mut bits = [0u64; 7];
    let mut c3 = 0;
    for &p in &w {
        if p != 2 {
            let i = pidx[p as usize];
            bits[i / 64] |= 1 << (i % 64);
            if p % 4 == 3 {
                c3 += 1;
            }
        }
    }
    Fam { w, sl, su: sl + 1, sf, bits, c3 }
}

// superset intervals (fixed point E) of the window of a family with S ~ sf.
// three = false: {x(S-x) < 1 <= (x+a)(S-x+b)}, a = 1/ZL, b = 2^-30.
// three = true : {x(S-x) < 1 <= (x+a)(S-x)},   a = 1/3001 + 1/ZL, b = 0.
pub fn window_intervals(sf: f64, a: f64, b: f64) -> Vec<(u128, u128)> {
    let eps = 1e-13; // bound on the f64 error of the discriminants (S has relative error < 1e-15)
    let pad = 1e-12;
    let so = sf + a + b; // outer: y(so - y) >= 1, y = x + a
    let d_out = so * so - 4.0;
    if d_out + eps < 0.0 {
        return vec![];
    }
    let ro = (d_out + eps).max(0.0).sqrt();
    let olo = (so - ro) / 2.0 - a - pad;
    let ohi = (so + ro) / 2.0 - a + pad;
    let d_in = sf * sf - 4.0;
    let mut iv: Vec<(f64, f64)> = Vec::new();
    if d_in - eps > 0.0 {
        let ri = (d_in - eps).sqrt();
        let ilo = (sf - ri) / 2.0 + pad; // removed: (ilo, ihi) surely inside x(S-x) > 1
        let ihi = (sf + ri) / 2.0 - pad;
        if ilo < ihi {
            iv.push((olo, ilo));
            iv.push((ihi, ohi));
        } else {
            iv.push((olo, ohi));
        }
    } else {
        iv.push((olo, ohi));
    }
    let ef = E as f64;
    iv.iter()
        .filter(|(l, h)| l <= h)
        .map(|&(l, h)| {
            let lo = if l <= 0.0 { 0u128 } else { ((l * ef) as u128).saturating_sub(4096) };
            let hi = (h * ef) as u128 + 4096;
            (lo, hi)
        })
        .collect()
}

// static stabbing structure: elementary segments with CSR lists of family indices
pub struct Stab {
    ends: Vec<u128>,
    start: Vec<u32>,
    list: Vec<u32>,
}
impl Stab {
    pub fn build(ivs: &[(u128, u128, u32)]) -> Stab {
        // ivs: (lo, hi inclusive, fam) ; the intervals of one family are merged first
        let mut by: HashMap<u32, Vec<(u128, u128)>> = HashMap::new();
        for &(l, h, f) in ivs {
            by.entry(f).or_default().push((l, h));
        }
        let mut merged: Vec<(u128, u128, u32)> = Vec::new();
        for (f, mut v) in by {
            v.sort();
            let mut cur = v[0];
            for &(l, h) in &v[1..] {
                if l <= cur.1 + 1 {
                    cur.1 = cur.1.max(h);
                } else {
                    merged.push((cur.0, cur.1, f));
                    cur = (l, h);
                }
            }
            merged.push((cur.0, cur.1, f));
        }
        let mut ends: Vec<u128> = Vec::new();
        for &(l, h, _) in &merged {
            ends.push(l);
            ends.push(h + 1);
        }
        ends.sort();
        ends.dedup();
        let ns = ends.len();
        let mut cnt = vec![0u32; ns + 1];
        for &(l, h, _) in &merged {
            let a = ends.binary_search(&l).unwrap();
            let b = ends.binary_search(&(h + 1)).unwrap();
            for s in a..b {
                cnt[s + 1] += 1;
            }
        }
        for s in 0..ns {
            cnt[s + 1] += cnt[s];
        }
        let mut list = vec![0u32; cnt[ns] as usize];
        let mut pos = cnt.clone();
        merged.sort_by_key(|e| e.2);
        for &(l, h, f) in &merged {
            let a = ends.binary_search(&l).unwrap();
            let b = ends.binary_search(&(h + 1)).unwrap();
            for s in a..b {
                list[pos[s] as usize] = f;
                pos[s] += 1;
            }
        }
        Stab { ends, start: cnt, list }
    }
    pub fn query(&self, t: u128) -> &[u32] {
        let i = self.ends.partition_point(|&e| e <= t);
        if i == 0 {
            return &[];
        }
        let s = i - 1;
        &self.list[self.start[s] as usize..self.start[s + 1] as usize]
    }
    pub fn ends_len(&self) -> usize {
        self.ends.len()
    }
    pub fn total(&self) -> usize {
        self.list.len()
    }
}

pub struct Idx3 {
    keys: Vec<u64>, // (pi << 41) | (res << 17) | fam
}
const FB: u32 = 17;
const RB: u32 = 24;

pub struct Run {
    pub c: Ctx,
    pub crt: Crt,
    pub q2: Vec<u32>,
    pub invp: Vec<Vec<u32>>, // [qi][pool idx]
    pub sbit: Vec<u64>,      // [pool idx]
    pub fcache: HashMap<u64, Vec<u64>>,
    pub fpool: Vec<u64>, // the full pool (odd primes <= 3000), also when c.pool is truncated in selftests
    pub invall: Vec<Vec<u32>>, // [pool idx of p][w] = w^{-1} mod p^2 (w <= 3000, w != p)
    // DFS
    pub m: usize,
    pub list2: bool,
    pub shard: Option<(usize, usize)>,
    pub first: Option<usize>,
    pub cur: Vec<u64>,
    pub idx: Vec<usize>,
    xs: Vec<[u32; 39]>,
    pub tgt: Vec<u32>,
    // Part II / III data
    pub fam: Vec<Fam>,
    pub stab: Option<Stab>,
    pub idx3: Option<Idx3>,
    pub sample: usize, // per-family counters for families with index % sample == 0
    pub famcnt: HashMap<usize, u64>,
    // counters
    pub leaves: u64,
    pub kept: u64,
    pub noinv: u64,
    pub fsurv: u64,
    pub surv: u64,
    pub uq: u64,
    pub win: u64,
    pub sub: u64,
    pub look: u64,
    pub p1pass: u64,
    pub casc: u64,
    pub lines: Vec<String>,
    // collect mode (selftests): kept leaves with their production kernel value
    pub collect: Option<usize>,
    pub got: Vec<(Vec<u64>, u64, Option<u64>)>,
    pub hash: u64,
    pub cstride: u64,
}

pub fn new_run(m: usize, list2: bool) -> Run {
    let c = ctx(9);
    let crt = crt_tables();
    let q2: Vec<u32> = crt.qs.iter().map(|&q| (q * q) as u32).collect();
    let invp: Vec<Vec<u32>> = (0..crt.qs.len()).map(|qi| c.pool.iter().map(|&p| crt.invp[qi][p as usize]).collect()).collect();
    let sbit: Vec<u64> = c.pool.iter().map(|&p| match crt.qs.iter().position(|&q| q == p) { Some(i) => 1u64 << i, None => 0 }).collect();
    let tgt: Vec<u32> = crt.qs.iter().map(|&q| q as u32).collect();
    Run {
        c,
        crt,
        q2,
        invp,
        sbit,
        fcache: HashMap::new(),
        fpool: primes_upto(3000).into_iter().filter(|&p| p != 2).collect(),
        invall: Vec::new(),
        m,
        list2,
        shard: None,
        first: None,
        cur: Vec::new(),
        idx: Vec::new(),
        xs: vec![[0u32; 39]; 10],
        tgt,
        fam: Vec::new(),
        stab: None,
        idx3: None,
        sample: usize::MAX,
        famcnt: HashMap::new(),
        leaves: 0,
        kept: 0,
        noinv: 0,
        fsurv: 0,
        surv: 0,
        uq: 0,
        win: 0,
        sub: 0,
        look: 0,
        p1pass: 0,
        casc: 0,
        lines: Vec::new(),
        collect: None,
        got: Vec::new(),
        hash: 0,
        cstride: 1,
    }
}

pub fn inv_all(pool: &[u64]) -> Vec<Vec<u32>> {
    pool.iter()
        .map(|&p| {
            let m = (p * p) as i64;
            (0..=3000i64).map(|w| if w < 2 || w as u64 % p == 0 { 0 } else { modinv(w, m).unwrap() as u32 }).collect()
        })
        .collect()
}

impl Run {
    pub fn ftab(&mut self, mask: u64) -> Vec<u64> {
        if let Some(f) = self.fcache.get(&mask) {
            return f.clone();
        }
        let n = self.crt.qs.len();
        let mut f = vec![0u64; n];
        for i in 0..n {
            if mask >> i & 1 == 1 {
                continue;
            }
            let q2 = self.crt.qs[i] * self.crt.qs[i];
            let mut inv: u64 = 1;
            for j in 0..n {
                if j != i && mask >> j & 1 == 0 {
                    inv = inv * self.crt.invsq[i][j] % q2;
                }
            }
            f[i] = (((inv as u128) << 64) / q2 as u128) as u64;
        }
        self.fcache.insert(mask, f.clone());
        f
    }
    fn cnow(&self, st: &St) -> u128 {
        let c = &self.c;
        if self.list2 {
            c.t167u + c.st20u + st.s20 + c.ex_l2 - c.sm20[st.f20]
        } else {
            let c1 = c.t167u + c.st21u + st.s21 + c.ex_one - c.sm21[st.f21];
            let c2 = c.t167u + c.st20u + st.s20 + c.ex_uq - c.sm20[st.f20];
            c1.max(c2)
        }
    }
    fn add(&self, st: &St, j: usize) -> St {
        let c = &self.c;
        let p = c.pool[j];
        let mut s = *st;
        s.xl += c.plo[j];
        s.xh += c.pup[j];
        if p > 281 {
            s.f21 += 1;
            s.s21 += c.pup[j];
        }
        if p > 277 {
            s.f20 += 1;
            s.s20 += c.pup[j];
        }
        s.mask |= self.sbit[j];
        s
    }
    pub fn run(&mut self) {
        self.cur = vec![2];
        self.idx = vec![];
        let st = St { xl: E / 2, xh: E / 2, mask: 1, ..Default::default() };
        if !self.list2 {
            for qi in 1..self.crt.qs.len() {
                self.xs[0][qi] = self.crt.invp[qi][2];
            }
        }
        let m = self.m;
        self.rec(0, m, st, 0);
    }
    fn rec(&mut self, i: usize, left: usize, st: St, depth: usize) {
        let cn = self.cnow(&st);
        if dead(cn) {
            return;
        }
        let n = self.c.pool.len();
        if i + left > n {
            return;
        }
        let (mut lo, mut hi) = (i, n + 1 - left);
        while lo < hi {
            let mid = (lo + hi) / 2;
            if too_big(st.xh + self.c.pup[mid], cn) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut j = lo;
        while j + left <= n {
            let up = st.xh + self.c.psu[j + left] - self.c.psu[j];
            if too_small(up, cn) {
                break;
            }
            if depth == 0 {
                if let Some(f) = self.first {
                    if j != f {
                        j += 1;
                        continue;
                    }
                }
            }
            if depth == 2 {
                if let Some((nsh, sh)) = self.shard {
                    let h = ((self.idx[0] as u64) * 1_000_003 + (self.idx[1] as u64) * 1009 + j as u64).wrapping_mul(0x9E3779B97F4A7C15);
                    if (h >> 40) as usize % nsh != sh {
                        j += 1;
                        continue;
                    }
                }
            }
            let ns = self.add(&st, j);
            self.cur.push(self.c.pool[j]);
            self.idx.push(j);
            if left == 1 {
                self.leaf(&ns, depth);
            } else {
                if !self.list2 {
                    for qi in 1..39 {
                        let q2 = self.q2[qi];
                        let mut x = self.xs[depth][qi] + self.invp[qi][j];
                        if x >= q2 {
                            x -= q2;
                        }
                        self.xs[depth + 1][qi] = x;
                    }
                }
                self.rec(j + 1, left - 1, ns, depth + 1);
            }
            self.cur.pop();
            self.idx.pop();
            j += 1;
        }
    }
    // production kernel: residues of the parent (xs[depth]) plus the last prime (pool index j)
    fn kern(&self, depth: usize, j: usize, mask: u64, f: &[u64]) -> Option<u64> {
        let mut s: u64 = 0;
        for qi in 1..39 {
            if mask >> qi & 1 == 1 {
                continue;
            }
            let q2 = self.q2[qi];
            let mut x = self.xs[depth][qi] + self.invp[qi][j];
            if x >= q2 {
                x -= q2;
            }
            let mut w = self.tgt[qi] + q2 - x;
            if w >= q2 {
                w -= q2;
            }
            let r = self.crt.invtab[qi][w as usize];
            if r == 0 {
                return None;
            }
            s = s.wrapping_add((r as u64).wrapping_mul(f[qi]));
        }
        Some(s)
    }
    // reference kernel from scratch (selftests)
    pub fn kern_ref(&self, a: &[u64], mask: u64, f: &[u64], tgt: &[u32]) -> Option<u64> {
        let mut s: u64 = 0;
        for qi in 0..39 {
            if mask >> qi & 1 == 1 {
                continue;
            }
            let q2 = self.q2[qi] as u64;
            let mut x: u64 = 0;
            for &p in a {
                x = (x + self.crt.invp[qi][p as usize] as u64) % q2;
            }
            let w = (tgt[qi] as u64 + q2 - x) % q2;
            let r = self.crt.invtab[qi][w as usize];
            if r == 0 {
                return None;
            }
            s = s.wrapping_add((r as u64).wrapping_mul(f[qi]));
        }
        Some(s)
    }
    fn leaf(&mut self, st: &St, depth: usize) {
        self.leaves += 1;
        let c = &self.c;
        if !(st.xh >= c.lo && st.xl <= c.hi) {
            return;
        }
        if self.list2 {
            if !(st.f20 <= 20 && keep(st.xl, st.xh, c.t167u + c.st20u - c.sm20[st.f20] + st.s20 + c.ex_l2)) {
                return;
            }
            self.kept += 1;
            self.hash = self.hash.wrapping_add(sethash(&self.cur));
            if let Some(lim) = self.collect {
                if self.got.len() < lim && self.kept % self.cstride == 0 {
                    self.got.push((self.cur.clone(), 0, None));
                }
            }
            if self.idx3.is_some() {
                self.part3(st);
            }
            return;
        }
        let one = keep(st.xl, st.xh, c.t167u + c.st21u - c.sm21[st.f21] + st.s21 + c.ex_one);
        let uq = keep(st.xl, st.xh, c.t167u + c.st20u - c.sm20[st.f20] + st.s20 + c.ex_uq);
        if !(one || uq) {
            return;
        }
        self.kept += 1;
        self.hash = self.hash.wrapping_add(sethash(&self.cur));
        // Part I
        let f = self.ftab(st.mask);
        let j = *self.idx.last().unwrap();
        let r = self.kern(depth, j, st.mask, &f);
        if let Some(lim) = self.collect {
            if self.got.len() < lim && self.kept % self.cstride == 0 {
                self.got.push((self.cur.clone(), st.mask, r));
            }
        }
        match r {
            None => self.noinv += 1,
            Some(s) => {
                if s <= THR64 || s > u64::MAX - ERR64 {
                    self.fsurv += 1;
                    let res = part1_exact(&self.c, &self.crt, &self.cur);
                    if res.contains("SURVIVOR") {
                        self.surv += 1;
                    }
                    self.lines.push(format!("FRACSURV A={:?} -> {}", self.cur, res));
                }
            }
        }
        if uq {
            self.uq += 1;
            if self.stab.is_some() {
                self.part2(st);
            }
        }
    }
    fn part2(&mut self, st: &St) {
        let e1 = (E + self.c.zl - 1) / self.c.zl;
        let e2: u128 = E >> 30;
        let fl: Vec<u32> = self.stab.as_ref().unwrap().query(st.xl).to_vec();
        for fi in fl {
            let fm = &self.fam[fi as usize];
            let (xl, xh, sl, su) = (st.xl, st.xh, fm.sl, fm.su);
            if sl > xh && xl * (sl - xh) >= E * E {
                continue;
            }
            if (xh + e1) * (su.saturating_sub(xl) + e2) < E * E {
                continue;
            }
            self.win += 1;
            if !self.idx.iter().all(|&i| fm.bits[i / 64] >> (i % 64) & 1 == 1) {
                continue;
            }
            self.sub += 1;
            if fi as usize % self.sample == 0 {
                *self.famcnt.entry(fi as usize).or_insert(0) += 1;
            }
            let b: Vec<u64> = fm.w.iter().cloned().filter(|p| !self.cur.contains(p)).collect();
            let (da, na) = dn(&self.cur);
            let (db, nb) = dn(&b);
            if let Some((u, z)) = int_ii(&da, &na, &db, &nb) {
                self.surv += 1;
                self.lines.push(format!("SURVIVOR partII W={:?} A={:?} u={} z={}", fm.w, self.cur, u, z));
            }
        }
    }
    pub fn build_idx3(&mut self) {
        if self.invall.is_empty() {
            self.invall = inv_all(&self.fpool);
        }
        let mut pidx = vec![usize::MAX; 3001];
        for (i, &p) in self.fpool.iter().enumerate() {
            pidx[p as usize] = i;
        }
        let mut keys: Vec<u64> = Vec::with_capacity(self.fam.len() * 58);
        assert!(self.fam.len() < (1 << FB));
        for (fi, fm) in self.fam.iter().enumerate() {
            for &p in &fm.w {
                if p == 2 {
                    continue;
                }
                let pi = pidx[p as usize];
                let r = self.res_w(pi, fm);
                keys.push(((pi as u64) << (FB + RB)) | ((r as u64) << FB) | fi as u64);
            }
        }
        keys.sort_unstable();
        self.idx3 = Some(Idx3 { keys });
    }
    // R_p(W) = sum_{w in W, w != p} w^{-1} mod p^2
    fn res_w(&self, pi: usize, fm: &Fam) -> u32 {
        let p = self.fpool[pi];
        let p2 = p * p;
        let row = &self.invall[pi];
        let mut s: u64 = 0;
        for &w in &fm.w {
            if w != p {
                s += row[w as usize] as u64;
            }
        }
        (s % p2) as u32
    }
    // p + sigma(A' \ p) mod p^2
    fn tgt_a(&self, pi: usize) -> u32 {
        let p = self.fpool[pi];
        let p2 = p * p;
        let row = &self.invall[pi];
        let mut s: u64 = p;
        for &a in &self.cur {
            if a != p {
                s += row[a as usize] as u64;
            }
        }
        (s % p2) as u32
    }
    fn part3(&mut self, st: &St) {
        let pi1 = *self.idx.last().unwrap();
        let t = self.tgt_a(pi1);
        let pre = ((pi1 as u64) << (FB + RB)) | ((t as u64) << FB);
        let keys = &self.idx3.as_ref().unwrap().keys;
        let a = keys.partition_point(|&k| k < pre);
        let b = keys.partition_point(|&k| k < pre + (1u64 << FB));
        let fl: Vec<u32> = keys[a..b].iter().map(|&k| (k & ((1 << FB) - 1)) as u32).collect();
        self.look += 1;
        let s3 = ru(3001) + (E + self.c.zl - 1) / self.c.zl;
        for fi in fl {
            let fm = &self.fam[fi as usize];
            if !self.idx.iter().all(|&i| fm.bits[i / 64] >> (i % 64) & 1 == 1) {
                continue;
            }
            let (xl, xh, sl, su) = (st.xl, st.xh, fm.sl, fm.su);
            if sl > xh && xl * (sl - xh) >= E * E {
                continue;
            }
            if (xh + s3) * su.saturating_sub(xl) < E * E {
                continue;
            }
            self.p1pass += 1;
            if fi as usize % self.sample == 0 {
                *self.famcnt.entry(fi as usize).or_insert(0) += 1;
            }
            // full cascade: 2 (mod 4) and every odd p of A'
            let nq = fm.w.len() - self.cur.len();
            let c3a = self.cur.iter().filter(|&&p| p % 4 == 3).count();
            let c3q = fm.c3 as usize - c3a;
            if (nq + 2 * c3q) % 4 != 2 {
                continue;
            }
            let mut ok = true;
            for &pi in self.idx.iter() {
                if self.res_w(pi, fm) != self.tgt_a(pi) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            self.casc += 1;
            let q: Vec<u64> = fm.w.iter().cloned().filter(|p| !self.cur.contains(p)).collect();
            let (da, na) = dn(&self.cur);
            let (dq, nq2) = dn(&q);
            let r = int_iii(&da, &na, &dq, &nq2);
            self.lines.push(format!("CASCADE partIII W#{} A={:?} int_iii={:?}", fi, self.cur, r.is_some()));
            if let Some((u, z)) = r {
                self.surv += 1;
                self.lines.push(format!("SURVIVOR partIII W={:?} A={:?} u={} z={}", fm.w, self.cur, u, z));
            }
        }
    }
}

fn sethash(a: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &p in a {
        h = (h ^ p).wrapping_mul(0x100000001b3);
    }
    h
}

pub fn stab_for(fam: &[Fam], three: bool, zl: u128) -> Stab {
    let a = if three { 1.0 / 3001.0 + 1.0 / zl as f64 } else { 1.0 / zl as f64 };
    let b = if three { 0.0 } else { 1.0 / (1u64 << 30) as f64 };
    let mut ivs = Vec::new();
    for (i, f) in fam.iter().enumerate() {
        for (l, h) in window_intervals(f.sf, a, b) {
            ivs.push((l, h, i as u32));
        }
    }
    Stab::build(&ivs)
}

fn done_set(files: &[String], tag: &str) -> std::collections::HashSet<usize> {
    let mut s = std::collections::HashSet::new();
    for f in files {
        if let Ok(t) = std::fs::read_to_string(f) {
            for l in t.lines() {
                if let Some(r) = l.strip_prefix(&format!("DONE {} shard=", tag)) {
                    let n: usize = r.split('/').next().unwrap().parse().unwrap();
                    s.insert(n);
                }
            }
        }
    }
    s
}

// worker: k9 work p12|p3 NW W OUTDIR
pub fn work(kind: &str, nw: usize, w: usize, dir: &str) {
    let three = kind == "p3";
    let nsh = if three { NSH3 } else { NSH12 };
    let tag = if three { "k9p3" } else { "k9p12" };
    let files: Vec<String> = (0..nw.max(8)).map(|i| format!("{}/k9_{}_w{}.out", dir, kind, i)).collect();
    let done = done_set(&files, tag);
    let out = format!("{}/k9_{}_w{}.out", dir, kind, w);
    let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&out).unwrap();
    let t0 = Instant::now();
    let mut r = if three { new_run(6, true) } else { new_run(7, false) };
    let fpath = if three { format!("{}/fam3_k9.txt", dir) } else { format!("{}/fam2_k9.txt", dir) };
    r.fam = load_fams(&fpath);
    r.sample = if three { 13061 } else { 2500 };
    if three {
        r.build_idx3();
        writeln!(o, "START {} w={}/{} fam={} keys={} t={:.1}s", tag, w, nw, r.fam.len(), r.idx3.as_ref().unwrap().keys.len(), t0.elapsed().as_secs_f64()).unwrap();
    } else {
        let st = stab_for(&r.fam, false, r.c.zl);
        writeln!(o, "START {} w={}/{} fam={} segs={} stablist={} t={:.1}s", tag, w, nw, r.fam.len(), st.ends.len(), st.total(), t0.elapsed().as_secs_f64()).unwrap();
        r.stab = Some(st);
    }
    for sh in (w..nsh).step_by(nw) {
        if done.contains(&sh) {
            continue;
        }
        if std::path::Path::new(&format!("{}/STOP9", dir)).exists() {
            writeln!(o, "STOPPED before shard {}", sh).unwrap();
            return;
        }
        let t1 = Instant::now();
        r.shard = Some((nsh, sh));
        r.leaves = 0;
        r.kept = 0;
        r.noinv = 0;
        r.fsurv = 0;
        r.surv = 0;
        r.uq = 0;
        r.win = 0;
        r.sub = 0;
        r.look = 0;
        r.p1pass = 0;
        r.casc = 0;
        r.lines.clear();
        r.famcnt.clear();
        r.hash = 0;
        r.run();
        for l in &r.lines {
            writeln!(o, "{}", l).unwrap();
        }
        let mut fc: Vec<_> = r.famcnt.iter().collect();
        fc.sort();
        for (f, n) in fc {
            writeln!(o, "FAMCNT {} shard={} fam={} n={}", tag, sh, f, n).unwrap();
        }
        if three {
            writeln!(o, "DONE {} shard={}/{} leaves={} kept={} lookups={} p1pass={} cascade={} survivors={} hash={:016x} t={:.1}s", tag, sh, nsh, r.leaves, r.kept, r.look, r.p1pass, r.casc, r.surv, r.hash, t1.elapsed().as_secs_f64()).unwrap();
        } else {
            writeln!(o, "DONE {} shard={}/{} leaves={} kept={} noinv={} frac_surv={} uq={} winII={} subII={} survivors={} hash={:016x} t={:.1}s", tag, sh, nsh, r.leaves, r.kept, r.noinv, r.fsurv, r.uq, r.win, r.sub, r.surv, r.hash, t1.elapsed().as_secs_f64()).unwrap();
        }
        o.flush().unwrap();
    }
    writeln!(o, "END {} w={}/{} t={:.1}s", tag, w, nw, t0.elapsed().as_secs_f64()).unwrap();
}
