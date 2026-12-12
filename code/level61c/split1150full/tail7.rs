// tail.rs : level 61, split 11+50.  DFS over the small primes of U (each prime -> P, Q or omitted)
// with a "tail reconstruction" certificate at the leaves.
//
// Setting: P (11 primes, 2 in P), Q (50 odd primes), z = max P >= Z0 = 10^9, F = P \ {z}.
// S = F cap [2,B], K = Q cap [3,B] known; T = F \ S, I = Q \ K unknown, all > B.
// d_S = D(S), X = D(T), n = N(F), Y = D(I) * n.  For every p in K:
//     Y * D(K \ p) = -d_S^2 * X^2   (mod p)            (crossing relation)
// hence Y = c X^2 (mod m), m = D(K), gcd(Y, X^2) = 1.  If 2 Ymax Wmax < m the pair (Y, X^2) is the
// first row (r_i, t_i) of the Euclidean scheme on (m, c) with r_i <= Ymax, and needs t_i > 0, t_i <= Wmax.
// Bounds on the unknown primes come from S(U) > 2, in fixed point 2^-60 with outward rounding;
// every prime of U other than z is assumed <= HCAP.  Floating point is used only to decide when to
// attempt the exact certificate; no exclusion depends on it.
//
// tail7.rs (2026-12-11, split1150full) = tail6.rs plus two changes that do not touch the search: env FORCEN
// (primes of index < FORCEN may not be omitted; production uses FORCEN=0, i.e. off, so the search is that of
// tail6.rs) and a file STOP in the working directory, which aborts like the time limit (INCOMPLETE + RESUME).
// The trace mode also accepts configurations with |Q| = 50 and no tail (r = 1), see gen30b.gp.
//
// tail6.rs (2026-12-10) = tail.rs plus three changes; the search space and hypotheses are unchanged.
// (A) Vertex bound on products of unknown primes.  cnt unknown distinct primes > B, each <= cap, with
//     reciprocal sum >= need.  Sorted, the j-th is >= l_j (j-th prime after B); x_j = 1/q_j lies in
//     c <= x_j <= u_j = 1/l_j, c = 1/cap, sum x_j >= need = sum u_j - delta.  -sum log x_j is convex, so its
//     maximum over this polytope is at a vertex: a set T of coordinates at c, at most one free coordinate,
//     the others at u_j.  |T| <= tmax = floor(delta / (u_cnt - c)); hence
//         prod q_j  <=  cap^tmax * prod_{j > tmax} l_j / (1 - delta_r l_cnt),  delta_r = delta - tmax (u_cnt - c).
//     (tmax = 0: product of any tp of them <= prod of the tp largest l_j / (1 - delta l_cnt).)
//     Evaluated in integers with outward rounding; used as min with the old chain bounds.
// (B) Complete core (tp = 0): for q in Q, D(Q) - q N(Q) = 0 (mod q^2); with D(Q) = n z + d, N(Q) = d z:
//         z = -d / (n - q d)   (mod q^2)   for every q in K,   depending on F and q only.
//     So z = z0 (mod D(K)^2) by an incremental CRT shared along the DFS path.  D(I) = (n z + d)/D(K) <= Imax
//     and Imax < n D(K) force z = z0 and n z0 + d <= D(K) Imax.  Same certificate inequality as before.
// (C) Incomplete core: the Euclidean scheme stops as soon as |t_i| > Wmax (t_i increases).
// (D) optional (env M4=1): z = -n (mod 4), proof at leaf_z; measured effect on the tree: none (it halves the flagged leaves).
// env: OLDB=1 disables (A); CHK=1 cross-checks (B) against the old residue computation at every tp=0 leaf.
use std::cmp::Ordering;
use std::time::Instant;

const L: usize = 10;
#[derive(Clone, Copy)]
struct Big {
    d: [u64; L],
}
impl Big {
    fn zero() -> Big {
        Big { d: [0; L] }
    }
    fn from_u64(x: u64) -> Big {
        let mut b = Big::zero();
        b.d[0] = x;
        b
    }
    fn from_u128(x: u128) -> Big {
        let mut b = Big::zero();
        b.d[0] = x as u64;
        b.d[1] = (x >> 64) as u64;
        b
    }
    // remainder modulo p < 2^32
    fn rem32(&self, p: u64) -> u64 {
        debug_assert!(p < (1u64 << 32));
        let mut r: u64 = 0;
        for i in (0..L).rev() {
            let x = self.d[i];
            if r == 0 && x == 0 {
                continue;
            }
            r = ((r << 32) | (x >> 32)) % p;
            r = ((r << 32) | (x & 0xFFFF_FFFF)) % p;
        }
        r
    }
    fn is_zero(&self) -> bool {
        self.d.iter().all(|&x| x == 0)
    }
    fn bits(&self) -> u32 {
        for i in (0..L).rev() {
            if self.d[i] != 0 {
                return 64 * i as u32 + 64 - self.d[i].leading_zeros();
            }
        }
        0
    }
    fn cmp(&self, o: &Big) -> Ordering {
        for i in (0..L).rev() {
            if self.d[i] != o.d[i] {
                return self.d[i].cmp(&o.d[i]);
            }
        }
        Ordering::Equal
    }
    fn mul_small(&mut self, k: u64) -> bool {
        let mut c: u128 = 0;
        for i in 0..L {
            let t = self.d[i] as u128 * k as u128 + c;
            self.d[i] = t as u64;
            c = t >> 64;
        }
        c == 0
    }
    fn add(&mut self, o: &Big) -> bool {
        let mut c = 0u128;
        for i in 0..L {
            let t = self.d[i] as u128 + o.d[i] as u128 + c;
            self.d[i] = t as u64;
            c = t >> 64;
        }
        c == 0
    }
    fn sub(&mut self, o: &Big) {
        let mut b = 0i128;
        for i in 0..L {
            let t = self.d[i] as i128 - o.d[i] as i128 - b;
            if t < 0 {
                self.d[i] = (t + (1i128 << 64)) as u64;
                b = 1;
            } else {
                self.d[i] = t as u64;
                b = 0;
            }
        }
        assert!(b == 0);
    }
    fn rem_small(&self, p: u64) -> u64 {
        let mut r: u128 = 0;
        for i in (0..L).rev() {
            r = ((r << 64) | self.d[i] as u128) % p as u128;
        }
        r as u64
    }
    fn div_small(&mut self, p: u64) -> u64 {
        let mut r: u128 = 0;
        for i in (0..L).rev() {
            let t = (r << 64) | self.d[i] as u128;
            self.d[i] = (t / p as u128) as u64;
            r = t % p as u128;
        }
        r as u64
    }
    fn shl(&self, k: u32) -> Option<Big> {
        if self.bits() + k > 64 * L as u32 {
            return None;
        }
        let w = (k / 64) as usize;
        let b = k % 64;
        let mut r = Big::zero();
        for i in (w..L).rev() {
            let mut x = self.d[i - w] << b;
            if b > 0 && i > w {
                x |= self.d[i - w - 1] >> (64 - b);
            }
            r.d[i] = x;
        }
        Some(r)
    }
    fn shr1(&mut self) {
        for i in 0..L {
            let hi = if i + 1 < L { self.d[i + 1] & 1 } else { 0 };
            self.d[i] = (self.d[i] >> 1) | (hi << 63);
        }
    }
    fn mul(&self, o: &Big) -> Option<Big> {
        let mut r = [0u64; 2 * L];
        for i in 0..L {
            if self.d[i] == 0 {
                continue;
            }
            let mut c: u128 = 0;
            for j in 0..L {
                let t = self.d[i] as u128 * o.d[j] as u128 + r[i + j] as u128 + c;
                r[i + j] = t as u64;
                c = t >> 64;
            }
            r[i + L] = c as u64;
        }
        for i in L..2 * L {
            if r[i] != 0 {
                return None;
            }
        }
        let mut b = Big::zero();
        b.d.copy_from_slice(&r[..L]);
        Some(b)
    }
    // (quotient, remainder), b > 0
    fn divrem(&self, b: &Big) -> (Big, Big) {
        let mut q = Big::zero();
        let mut a = *self;
        let (ba, bb) = (a.bits(), b.bits());
        if ba < bb {
            return (q, a);
        }
        let sh = ba - bb;
        let mut cur = b.shl(sh).unwrap();
        let mut k = sh as i64;
        while k >= 0 {
            if a.cmp(&cur) != Ordering::Less {
                a.sub(&cur);
                q.d[(k / 64) as usize] |= 1u64 << (k % 64);
            }
            cur.shr1();
            k -= 1;
        }
        (q, a)
    }
    fn to_dec(&self) -> String {
        let mut a = *self;
        let mut parts: Vec<u64> = Vec::new();
        while !a.is_zero() {
            parts.push(a.div_small(1_000_000_000_000_000_000));
        }
        if parts.is_empty() {
            return "0".to_string();
        }
        let mut s = format!("{}", parts[parts.len() - 1]);
        for i in (0..parts.len() - 1).rev() {
            s.push_str(&format!("{:018}", parts[i]));
        }
        s
    }
}

fn inv_small(a: u64, p: u64) -> u64 {
    // p prime, a != 0 mod p
    let (mut r0, mut r1) = (p as i64, (a % p) as i64);
    let (mut t0, mut t1) = (0i64, 1i64);
    while r1 != 0 {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        r0 = r1;
        r1 = r2;
        let t2 = t0 - q * t1;
        t0 = t1;
        t1 = t2;
    }
    assert!(r0 == 1);
    (((t0 % p as i64) + p as i64) % p as i64) as u64
}

// residues res[j] modulo ps[j] -> (c, m) with 0 <= c < m = prod ps
fn crt(ps: &[u64], res: &[u64]) -> (Big, Big) {
    let mut c = Big::zero();
    let mut m = Big::from_u64(1);
    for j in 0..ps.len() {
        let p = ps[j];
        let cm = c.rem32(p);
        let mm = m.rem32(p);
        let t = (res[j] + p - cm) % p * inv_small(mm, p) % p;
        let mut add = m;
        assert!(add.mul_small(t));
        assert!(c.add(&add));
        assert!(m.mul_small(p));
    }
    (c, m)
}

// rows r0 = m, t0 = 0; r1 = c, t1 = 1; r_i = (-1)^(i+1) |t_i| c (mod m).
// Returns (r_i, |t_i|, i) for the first i >= 1 with r_i <= ymax.
fn eea(m: &Big, c: &Big, ymax: &Big) -> (Big, Big, u32) {
    let (mut r0, mut r1) = (*m, *c);
    let (mut t0, mut t1) = (Big::zero(), Big::from_u64(1));
    let mut i = 1u32;
    while r1.cmp(ymax) == Ordering::Greater {
        let (q, r2) = r0.divrem(&r1);
        let qt = q.mul(&t1).unwrap();
        let mut t2 = t0;
        assert!(t2.add(&qt));
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
        i += 1;
    }
    (r1, t1, i)
}

// same scheme, stopped as soon as |t_i| > wmax (|t_i| is increasing): None means that the first row with
// r_i <= ymax has |t_i| > wmax.
fn eea_stop(m: &Big, c: &Big, ymax: &Big, wmax: &Big) -> Option<(Big, Big, u32)> {
    let (mut r0, mut r1) = (*m, *c);
    let (mut t0, mut t1) = (Big::zero(), Big::from_u64(1));
    let mut i = 1u32;
    while r1.cmp(ymax) == Ordering::Greater {
        if t1.cmp(wmax) == Ordering::Greater {
            return None;
        }
        let (q, r2) = r0.divrem(&r1);
        let qt = q.mul(&t1).unwrap();
        let mut t2 = t0;
        assert!(t2.add(&qt));
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
        i += 1;
    }
    Some((r1, t1, i))
}

// an integer >= b * 2^60 / den  (0 < den <= 2^60); relative excess < 2^-56
fn scale_up(b: Big, den: u128) -> Option<Big> {
    let mut b = b;
    if den >= (1u128 << 57) {
        let g = ((1u128 << 120) / den + 1) as u64; // >= 2^120 / den, <= 2^63 + 1
        if !b.mul_small(g) {
            return None;
        }
        // ceil(b / 2^60)
        let mut r = Big::zero();
        for i in 0..L {
            let lo = b.d[i] >> 60;
            let hi = if i + 1 < L { b.d[i + 1] << 4 } else { 0 };
            r.d[i] = lo | hi;
        }
        if !r.add(&Big::from_u64(1)) {
            return None;
        }
        return Some(r);
    }
    let mut b = b.shl(FP)?;
    b.div_small(den as u64);
    Some(b)
}

// inverse of a modulo the prime p (0 < a < p), from a table when p < tab.len()
#[inline]
fn inv_t(tab: &[Vec<u16>], a: u64, p: u64) -> u64 {
    assert!(a != 0);
    if (p as usize) < tab.len() {
        tab[p as usize][a as usize] as u64
    } else {
        inv_small(a, p)
    }
}

// inverse of a modulo q^2 (q prime, q^2 < 2^32, q not dividing a): one Newton step from the inverse modulo q
#[inline]
fn inv_q2(tab: &[Vec<u16>], a: u64, q: u64) -> u64 {
    let q2 = q * q;
    let a = a % q2;
    let x = inv_t(tab, a % q, q);
    x * ((2 + q2 - a * x % q2) % q2) % q2
}

// crt() with table inverses and 32-bit remainders (moduli < 2^32)
fn crt_t(tab: &[Vec<u16>], ps: &[u64], res: &[u64]) -> (Big, Big) {
    let mut c = Big::zero();
    let mut m = Big::from_u64(1);
    for j in 0..ps.len() {
        let p = ps[j];
        let cm = c.rem32(p);
        let mm = m.rem32(p);
        let t = (res[j] + p - cm) % p * inv_t(tab, mm, p) % p;
        let mut add = m;
        assert!(add.mul_small(t));
        assert!(c.add(&add));
        assert!(m.mul_small(p));
    }
    (c, m)
}

fn inv_mod(a: u64, m: u64) -> u64 {
    // gcd(a, m) = 1, m < 2^32
    let (mut r0, mut r1) = (m as i64, (a % m) as i64);
    let (mut t0, mut t1) = (0i64, 1i64);
    while r1 != 0 {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        r0 = r1;
        r1 = r2;
        let t2 = t0 - q * t1;
        t0 = t1;
        t1 = t2;
    }
    assert!(r0 == 1, "inv_mod: not coprime");
    (((t0 % m as i64) + m as i64) % m as i64) as u64
}

const FP: u32 = 60;
const Z0: u128 = 1_000_000_000;

struct St {
    pr: Vec<u64>,
    up: Vec<u128>,
    dn: Vec<u128>,
    psup: Vec<u128>,
    lg: Vec<f64>,
    s: Vec<usize>,
    k: Vec<usize>,
    as_up: u128,
    as_dn: u128,
    ak_up: u128,
    ak_dn: u128,
    lgm: f64,
    lgds: f64,
    pre: Vec<u8>,
    split: usize,
    nsh: u64,
    sh: u64,
    start: u64,
    splitcnt: u64,
    hcap: u64,
    margin: f64,
    invz: u128,
    nodes: u64,
    leaves: u64,
    cands: u64,
    certfail: u64,
    pruned: u64,
    maxidx: usize,
    sumleafidx: u64,
    t0: Instant,
    tlim: f64,
    abort: bool,
    dump: u64,
    lastprint: f64,
    countonly: bool,
    nkill: u64,
    hpcap: u64,
    forcen: usize,
    hist: [u64; 11],
    truth: Option<(Big, Big)>,
    tracechk: u64,
    histidx: [u64; 11],
    plg: Vec<f64>,
    dst: Vec<u128>,
    nst: Vec<u128>,
    zs: Vec<Big>,
    ms: Vec<Big>,
    zvalid: usize,
    oldb: bool,
    invt: Vec<Vec<u16>>,
    m4: bool,
    chk: bool,
    nchk: u64,
    tightwin: u64,
}

impl St {
    fn feasible(&self, idx: usize) -> bool {
        let tp = 10 - self.s.len();
        let tq = 50 - self.k.len();
        let base = self.psup[idx];
        let tau = self.psup[idx + tp] - base;
        let iota = self.psup[idx + tq] - base;
        let v = self.psup[idx + tp + tq] - base;
        let a = self.as_up + tau + self.invz;
        let b = self.ak_up + iota;
        let s = self.as_up + self.ak_up + v + self.invz;
        let one: u128 = 1u128 << (2 * FP);
        let prod = if 2 * a <= s {
            a * (s - a)
        } else if 2 * b <= s {
            b * (s - b)
        } else {
            (s * s + 3) / 4
        };
        if prod < one {
            return false;
        }
        if self.as_dn * self.ak_dn >= one {
            return false;
        }
        true
    }

    // n = N(S) mod p for a complete S (p not in S)
    fn nmod(&self, p: u64) -> u64 {
        let mut prod = 1u64;
        for &j in &self.s {
            prod = prod * (self.pr[j] % p) % p;
        }
        let mut sum = 0u64;
        for &j in &self.s {
            sum = (sum + prod * inv_small(self.pr[j] % p, p)) % p;
        }
        sum
    }

    // Leaf with F = S complete (tp = 0).  With A = d D(K) - n N(K):  A D(I) - n D(K) N(I) = d^2, so
    // D(I) = d^2 / A (mod n D(K)), i.e. D(I) = d / D(K) (mod n) and D(I) = -d^2 / (n D(K\p)) (mod p), p in K.
    // If Imax < n D(K), D(I) is that residue rho, and a solution needs rho <= Imax.
    // (old computation, kept as an independent cross-check for CHK=1: returns rho in [0, n D(K)))
    fn rho_old(&self, ds: &Big) -> Option<Big> {
        let mut n = Big::zero();
        for a in 0..self.s.len() {
            let mut term = Big::from_u64(1);
            for b in 0..self.s.len() {
                if b != a {
                    assert!(term.mul_small(self.pr[self.s[b]]));
                }
            }
            assert!(n.add(&term));
        }
        let ps: Vec<u64> = self.k.iter().map(|&j| self.pr[j]).collect();
        let nk = ps.len();
        let mut res = vec![0u64; nk];
        for a in 0..nk {
            let p = ps[a];
            let mut dk = 1u64;
            for b in 0..nk {
                if b != a {
                    dk = dk * (ps[b] % p) % p;
                }
            }
            let dsm = ds.rem_small(p);
            let nm = n.rem_small(p);
            assert!(nm != 0);
            let neg = (p - dsm * dsm % p) % p;
            res[a] = neg * inv_small(nm * dk % p, p) % p;
        }
        let (rk, m) = crt(&ps, &res);
        n.mul(&m)?;
        // inverse of m modulo n
        let one = Big::from_u64(1);
        let (_, mr) = m.divrem(&n);
        let (g, t, i) = eea(&n, &mr, &one);
        assert!(g.bits() == 1, "gcd(D(K), n) != 1");
        let (_, tr) = t.divrem(&n);
        let minv = if i % 2 == 1 {
            tr
        } else {
            let mut x = n;
            x.sub(&tr);
            x
        };
        // rho_n = d * minv mod n ; w = (rho_n - rk) * minv mod n ; rho = rk + m * w
        let (_, dr) = ds.divrem(&n);
        let (_, rho_n) = dr.mul(&minv).unwrap().divrem(&n);
        let (_, rkn) = rk.divrem(&n);
        let mut diff = rho_n;
        if diff.cmp(&rkn) == Ordering::Less {
            assert!(diff.add(&n));
        }
        diff.sub(&rkn);
        let (_, w) = diff.mul(&minv).unwrap().divrem(&n);
        let mut rho = m.mul(&w).unwrap();
        assert!(rho.add(&rk));
        Some(rho)
    }

    // d = D(S), n = N(S) as u128 (S complete or not); None on overflow
    fn dn128(&self) -> Option<(u128, u128)> {
        let (mut d, mut n) = (1u128, 0u128);
        for &j in &self.s {
            let p = self.pr[j] as u128;
            n = n.checked_mul(p)?.checked_add(d)?;
            d = d.checked_mul(p)?;
        }
        Some((d, n))
    }

    // extend the cached CRT of z modulo prod_{q in K} q^2 to the whole of K.  false on overflow.
    fn extend_z(&mut self, d: u128, n: u128) -> bool {
        while self.zvalid < self.k.len() {
            let i = self.zvalid;
            let q = self.pr[self.k[i]];
            let q2 = q * q;
            assert!(q2 < (1u64 << 32));
            let c64 = ((1u128 << 64) % q2 as u128) as u64;
            let nm = (((n >> 64) as u64 % q2) * c64 + (n as u64) % q2) % q2;
            let dm = (((d >> 64) as u64 % q2) * c64 + (d as u64) % q2) % q2;
            let den = (nm + q2 - q * (dm % q) % q2) % q2; // n - q d (mod q^2)
            let zeta = (q2 - dm) % q2 * inv_q2(&self.invt, den, q) % q2;
            let zm = self.zs[i].rem32(q2);
            let mm = self.ms[i].rem32(q2);
            let t = (zeta + q2 - zm) % q2 * inv_q2(&self.invt, mm, q) % q2;
            let mut add = self.ms[i];
            if !add.mul_small(t) {
                return false;
            }
            let mut z = self.zs[i];
            if !z.add(&add) {
                return false;
            }
            let mut m = self.ms[i];
            if !m.mul_small(q2) {
                return false;
            }
            self.zs[i + 1] = z;
            self.ms[i + 1] = m;
            self.zvalid = i + 1;
        }
        true
    }

    // Leaf with F = S complete (tp = 0), see (B) in the header.  imax >= D(I).
    fn leaf_z(&mut self, idx: usize, tq: usize, ds: &Big, imax: &Big) -> bool {
        let (d, n) = match self.dn128() {
            Some(x) => x,
            None => {
                self.certfail += 1;
                return false;
            }
        };
        let nb = Big::from_u128(n);
        let mut dk = Big::from_u64(1);
        for a in 0..self.k.len() {
            if !dk.mul_small(self.pr[self.k[a]]) {
                self.certfail += 1;
                return false;
            }
        }
        let nd = match nb.mul(&dk) {
            Some(x) => x,
            None => {
                self.certfail += 1;
                return false;
            }
        };
        // (D) mod 4: 2 in F, so d = 2 (mod 4), z odd, N(Q) = d z = 2 (mod 4); N(Q) = D(Q) * sum_q q (mod 4) and
        // sum_q q = 50 + 2 t3(Q) (mod 4), so t3(Q) is even, D(Q) = n z + d = 1 (mod 4), z = -n (mod 4).
        // Hence z is known modulo 4 D(K)^2 and the certificate needs only Imax < 4 n D(K).
        let use4 = self.m4 && self.s[0] == 0 && self.k.len() + tq == 50;
        let mut ndc = nd;
        if use4 {
            assert!(n % 2 == 1 && d % 4 == 2);
            if !ndc.mul_small(4) {
                self.certfail += 1;
                return false;
            }
        }
        if imax.cmp(&ndc) != Ordering::Less {
            self.certfail += 1;
            return false;
        }
        if !self.extend_z(d, n) {
            self.certfail += 1;
            return false;
        }
        let mut z0 = self.zs[self.k.len()];
        if use4 {
            let r4 = (4 - (n % 4) as u64) % 4;
            let t = (r4 + 4 - (z0.d[0] & 3)) & 3; // D(K)^2 = 1 (mod 4)
            let mut add = self.ms[self.k.len()];
            if !add.mul_small(t) || !z0.add(&add) {
                self.certfail += 1;
                return false;
            }
        }
        let lhs = match nb.mul(&z0) {
            Some(mut x) => {
                if x.add(&Big::from_u128(d)) {
                    Some(x)
                } else {
                    None
                }
            }
            None => None,
        };
        let rhs = dk.mul(imax);
        let (lhs, rhs) = match (lhs, rhs) {
            (Some(x), Some(y)) => (x, y),
            _ => {
                self.certfail += 1;
                return false;
            }
        };
        if self.chk {
            // n z0 + d = D(K) rho' with rho' = rho_old (mod n D(K))
            let (rq, rr) = lhs.divrem(&dk);
            assert!(rr.is_zero(), "CHK: D(K) does not divide n z0 + d");
            let ro = self.rho_old(ds).expect("CHK: overflow in old computation");
            let (_, a) = rq.divrem(&nd);
            assert!(a.cmp(&ro) == Ordering::Equal, "CHK: rho mismatch");
            self.nchk += 1;
        }
        if lhs.cmp(&rhs) == Ordering::Greater {
            return true; // z0 > zmax: no solution under this node
        }
        let (rho, rr) = lhs.divrem(&dk);
        assert!(rr.is_zero());
        let mut cand = true;
        // D(I) is a product of tq distinct primes > B: at least the product of the next tq primes,
        // and coprime to every prime <= B
        let mut imin = Big::from_u64(1);
        for j in 0..tq {
            assert!(imin.mul_small(self.pr[idx + j]));
        }
        if rho.cmp(&imin) == Ordering::Less {
            cand = false;
        }
        for j in 0..idx {
            if cand && rho.rem_small(self.pr[j]) == 0 {
                cand = false;
            }
        }
        if cand {
            self.cands += 1;
            let sl: Vec<u64> = self.s.iter().map(|&j| self.pr[j]).collect();
            let ps: Vec<u64> = self.k.iter().map(|&j| self.pr[j]).collect();
            println!("CAND0 tq={} B={} S={:?} K={:?} rho={}", tq, self.pr[idx - 1], sl, ps, rho.to_dec());
        }
        true
    }

    // (A) of the header, exact.  Upper bound for the product of cnt unknown distinct primes > pr[idx-1],
    // each <= cap, with reciprocal sum >= need * 2^-60.  None: not available (overflow or tmax >= cnt).
    fn tight(&self, idx: usize, cnt: usize, need: i128, cap: u64) -> Option<Big> {
        if cnt == 0 {
            return Some(Big::from_u64(1));
        }
        let delta = (self.psup[idx + cnt] - self.psup[idx]) as i128 - need; // >= true slack
        if delta < 0 {
            return Some(Big::zero()); // no such primes
        }
        let last = idx + cnt - 1;
        let one: u128 = 1u128 << FP;
        let cup = ((one + cap as u128 - 1) / cap as u128) as i128; // >= 2^60 / cap
        let w = self.dn[last] as i128 - cup; // <= (u_cnt - c) 2^60
        if w <= 0 {
            return None;
        }
        let tmax = (delta / w) as usize;
        if tmax >= cnt {
            return None;
        }
        let dr = (delta - tmax as i128 * w) as u128; // < w <= 2^60 / l_cnt
        let den = one - dr * self.pr[last] as u128; // > 0
        let mut b = Big::from_u64(1);
        for j in tmax..cnt {
            if !b.mul_small(self.pr[idx + j]) {
                return None;
            }
        }
        for _ in 0..tmax {
            if !b.mul_small(cap) {
                return None;
            }
        }
        let mut b = scale_up(b, den)?;
        if !b.add(&Big::from_u64(1)) {
            return None;
        }
        Some(b)
    }

    // (A), tmax = 0 only: product of any tp of mu unknown primes as in tight()
    fn tight_top(&self, idx: usize, mu: usize, tp: usize, need: i128, cap: u64) -> Option<Big> {
        if tp == 0 {
            return Some(Big::from_u64(1));
        }
        let delta = (self.psup[idx + mu] - self.psup[idx]) as i128 - need;
        if delta < 0 {
            return Some(Big::zero());
        }
        let last = idx + mu - 1;
        let one: u128 = 1u128 << FP;
        let cup = ((one + cap as u128 - 1) / cap as u128) as i128;
        let w = self.dn[last] as i128 - cup;
        if w <= 0 || delta >= w {
            return None;
        }
        let den = one - delta as u128 * self.pr[last] as u128;
        let mut b = Big::from_u64(1);
        for j in mu - tp..mu {
            if !b.mul_small(self.pr[idx + j]) {
                return None;
            }
        }
        let mut b = scale_up(b, den)?;
        if !b.add(&Big::from_u64(1)) {
            return None;
        }
        Some(b)
    }

    // floating-point images of tight / tight_top (used only to decide when to attempt the certificate)
    fn lg_tight(&self, idx: usize, cnt: usize, need: i128, cap: u64, top: usize) -> Option<f64> {
        if cnt == 0 || top == 0 {
            return Some(0.0);
        }
        let delta = (self.psup[idx + cnt] - self.psup[idx]) as i128 - need;
        if delta < 0 {
            return Some(f64::NEG_INFINITY);
        }
        let last = idx + cnt - 1;
        let one: u128 = 1u128 << FP;
        let cup = ((one + cap as u128 - 1) / cap as u128) as i128;
        let w = self.dn[last] as i128 - cup;
        if w <= 0 {
            return None;
        }
        let tmax = (delta / w) as usize;
        if tmax >= cnt || (top < cnt && tmax > 0) {
            return None;
        }
        let dr = (delta - tmax as i128 * w) as f64 / one as f64;
        let f = -(1.0 - dr * self.pr[last] as f64).log2();
        if top < cnt {
            return Some(self.plg[idx + cnt] - self.plg[idx + cnt - top] + f);
        }
        Some(self.plg[idx + cnt] - self.plg[idx + tmax] + tmax as f64 * (cap as f64).log2() + f)
    }

    // floating-point image of bounds(): values in out[..cnt], returns log2 of their product
    fn chain_lg(&self, idx: usize, cnt: usize, need: i128, cap: u64, out: &mut [f64; 64]) -> f64 {
        let base = self.psup[idx];
        let sc = (1u128 << FP) as f64;
        let nf = need as f64 / sc;
        let capf = cap as f64;
        let (mut acc, mut prod) = (0.0f64, 1.0f64);
        for i in 1..=cnt {
            let g = nf - (self.psup[idx + i - 1] - base) as f64 / sc;
            let b = if g <= 0.0 { capf } else { ((cnt - i + 1) as f64 / g).min(capf).max(1.0) };
            out[i - 1] = b;
            prod *= b;
            if prod > 1e200 {
                acc += prod.log2();
                prod = 1.0;
            }
        }
        acc + prod.log2()
    }

    // bounds b_j on the j-th smallest of cnt unknown primes > B whose reciprocal sum exceeds need (2^-60 units)
    fn bounds(&self, idx: usize, cnt: usize, need: i128, cap: u64) -> Vec<u64> {
        let base = self.psup[idx];
        let mut v: Vec<u64> = Vec::with_capacity(cnt);
        for i in 1..=cnt {
            let sprev = (self.psup[idx + i - 1] - base) as i128;
            let g = need - sprev;
            let b = if g <= 0 {
                cap
            } else {
                let q = (((cnt - i + 1) as u128) << FP) / (g as u128);
                if q > cap as u128 {
                    cap
                } else if q == 0 {
                    1
                } else {
                    q as u64
                }
            };
            v.push(b);
        }
        v
    }

    fn try_leaf(&mut self, idx: usize) -> bool {
        let tp = 10 - self.s.len();
        let tq = 50 - self.k.len();
        let mu = tp + tq;
        // cheap necessary condition for the float test below (each bound is >= the product of the next primes)
        let lmin = self.plg[idx + mu] - self.plg[idx];
        if tp == 0 {
            if self.lgm + self.lgds + 3.0 < lmin + self.margin {
                return false;
            }
        } else if self.lgm < self.lgds + 2.0 + lmin + 2.0 * (self.plg[idx + tp] - self.plg[idx]) + self.margin {
            return false;
        }
        let base = self.psup[idx];
        let one2: u128 = 1u128 << (2 * FP);
        let a_p = self.as_up + (self.psup[idx + tp] - base) + self.invz; // >= sigma(P)
        let b_q = self.ak_up + (self.psup[idx + tq] - base); // >= sigma(Q)
        // joint: S(U) > 2 ; sides: sigma(Q) = 1/sigma(P) >= 1/a_p, sigma(P) >= 1/b_q
        let need: i128 = (2i128 << FP) - self.as_up as i128 - self.ak_up as i128 - self.invz as i128;
        let need_i: i128 = (one2 / a_p) as i128 - self.ak_up as i128;
        let need_t: i128 = (one2 / b_q) as i128 - self.as_up as i128 - self.invz as i128;
        {
            // floating-point test: decides only whether the exact certificate is attempted
            let mut buf = [0.0f64; 64];
            let mut buf2 = [0.0f64; 64];
            let mut lgall = self.chain_lg(idx, mu, need, self.hcap, &mut buf);
            let mut lgi = self.chain_lg(idx, tq, need_i, self.hcap, &mut buf2);
            let mut lgx = 0.0f64;
            if tp > 0 {
                let hp = self.hpcap as f64;
                for x in buf[..mu].iter_mut() {
                    *x = x.min(hp);
                }
                buf[..mu].sort_by(|a, b| a.partial_cmp(b).unwrap());
                let top: f64 = buf[mu - tp..mu].iter().map(|x| x.log2()).sum();
                lgx = self.chain_lg(idx, tp, need_t, self.hpcap, &mut buf2).min(top);
            }
            if !self.oldb {
                if let Some(x) = self.lg_tight(idx, mu, need, self.hcap, mu) {
                    lgall = lgall.min(x);
                }
                if let Some(x) = self.lg_tight(idx, tq, need_i, self.hcap, tq) {
                    lgi = lgi.min(x);
                }
                if tp > 0 {
                    if let Some(x) = self.lg_tight(idx, tp, need_t, self.hpcap, tp) {
                        lgx = lgx.min(x);
                    }
                    if let Some(x) = self.lg_tight(idx, mu, need, self.hcap, tp) {
                        lgx = lgx.min(x);
                    }
                }
            }
            let lgxi = lgall.min(lgx + lgi);
            if tp == 0 {
                let lgn = match self.dn128() {
                    Some((_, n)) => (n as f64).log2(),
                    None => self.lgds - 0.5,
                };
                let g4 = if self.m4 && self.s[0] == 0 { 2.0 } else { 0.0 };
                if self.lgm + lgn + g4 < lgxi + self.margin {
                    return false;
                }
            } else if self.lgm < 2.0 + self.lgds + lgxi + 2.0 * lgx + self.margin {
                return false;
            }
        }
        if self.countonly {
            self.hist[tp] += 1;
            self.histidx[tp] += idx as u64;
            return true;
        }
        // exact bounds
        let prodv = |w: &[u64]| -> Option<Big> {
            let mut b = Big::from_u64(1);
            for &x in w {
                if !b.mul_small(x) {
                    return None;
                }
            }
            Some(b)
        };
        let minb = |a: Option<Big>, b: Option<Big>| -> Option<Big> {
            match (a, b) {
                (Some(x), Some(y)) => Some(if x.cmp(&y) == Ordering::Less { x } else { y }),
                (Some(x), None) => Some(x),
                (None, y) => y,
            }
        };
        let mut ds = Big::from_u64(1);
        for &j in &self.s {
            assert!(ds.mul_small(self.pr[j]));
        }
        let (mut xmax, mut imax, mut allb) = (None, None, None);
        let mut fast = false;
        if !self.oldb {
            let tx = minb(self.tight(idx, tp, need_t, self.hpcap), self.tight_top(idx, mu, tp, need, self.hcap));
            let ti = self.tight(idx, tq, need_i, self.hcap);
            let ta = self.tight(idx, mu, need, self.hcap);
            if tx.is_some() && (ta.is_some() || ti.is_some()) {
                xmax = tx;
                imax = ti;
                allb = ta;
                fast = true;
                self.tightwin += 1;
            }
        }
        if !fast {
            let v = self.bounds(idx, mu, need, self.hcap);
            let vi = self.bounds(idx, tq, need_i, self.hcap);
            let vt = self.bounds(idx, tp, need_t, self.hpcap);
            let mut vs: Vec<u64> = v.iter().map(|&x| x.min(self.hpcap)).collect();
            vs.sort();
            xmax = minb(prodv(&vt), prodv(&vs[mu - tp..]));
            imax = prodv(&vi);
            allb = prodv(&v);
        }
        if !fast && !self.oldb {
            let (x0, i0, a0) = (xmax, imax, allb);
            xmax = minb(xmax, self.tight(idx, tp, need_t, self.hpcap));
            xmax = minb(xmax, self.tight_top(idx, mu, tp, need, self.hcap));
            imax = minb(imax, self.tight(idx, tq, need_i, self.hcap));
            allb = minb(allb, self.tight(idx, mu, need, self.hcap));
            let lt = |a: Option<Big>, b: Option<Big>| match (a, b) {
                (Some(x), Some(y)) => x.cmp(&y) == Ordering::Less,
                (Some(_), None) => true,
                _ => false,
            };
            if lt(xmax, x0) || lt(imax, i0) || lt(allb, a0) {
                self.tightwin += 1;
            }
        }
        let ximax = minb(allb, match (xmax, imax) {
            (Some(x), Some(y)) => x.mul(&y),
            _ => None,
        });
        let (xmax, ximax) = match (xmax, ximax) {
            (Some(x), Some(y)) => (x, y),
            _ => {
                self.certfail += 1;
                return false;
            }
        };
        if let Some((tx, ti)) = self.truth {
            let txi = tx.mul(&ti).unwrap();
            assert!(tx.cmp(&xmax) != Ordering::Greater, "TRACE: X bound violated");
            assert!(txi.cmp(&ximax) != Ordering::Greater, "TRACE: X*D(I) bound violated");
            self.tracechk += 1;
            if tp == 0 {
                // decide the leaf by the certificate inequality alone (the configuration is not a solution)
                let mut n = Big::zero();
                for a in 0..self.s.len() {
                    let mut term = Big::from_u64(1);
                    for b in 0..self.s.len() {
                        if b != a {
                            assert!(term.mul_small(self.pr[self.s[b]]));
                        }
                    }
                    assert!(n.add(&term));
                }
                let mut m = Big::from_u64(1);
                for &j in &self.k {
                    assert!(m.mul_small(self.pr[j]));
                }
                return match n.mul(&m) {
                    Some(nm) => ximax.cmp(&nm) == Ordering::Less,
                    None => false,
                };
            }
        }
        self.hist[tp] += 1;
        self.histidx[tp] += idx as u64;
        if tp == 0 {
            let r = self.leaf_z(idx, tq, &ds, &ximax);
            if !r {
                self.hist[tp] -= 1;
                self.histidx[tp] -= idx as u64;
            }
            return r;
        }
        self.hist[tp] -= 1;
        self.histidx[tp] -= idx as u64;
        let mut ymax = ds;
        let ok = ymax.mul_small(2);
        let ymax = match (ok, ymax.mul(&ximax)) {
            (true, Some(y)) => y,
            _ => {
                self.certfail += 1;
                return false;
            }
        };
        let wmax = match xmax.mul(&xmax) {
            Some(w) => w,
            None => {
                self.certfail += 1;
                return false;
            }
        };
        let ps: Vec<u64> = self.k.iter().map(|&j| self.pr[j]).collect();
        let nk = ps.len();
        let mut res = vec![0u64; nk];
        let mut dkb = Big::from_u64(1);
        for a in 0..nk {
            assert!(dkb.mul_small(ps[a]));
        }
        for a in 0..nk {
            let p = ps[a];
            assert!(p < 65536);
            let dk = dkb.rem32(p * p) / p; // D(K \ p) mod p
            let dsm = ds.rem32(p);
            let neg = (p - dsm * dsm % p) % p;
            res[a] = neg * inv_t(&self.invt, dk % p, p) % p;
        }
        let (c, m) = crt_t(&self.invt, &ps, &res);
        let lhs = match ymax.mul(&wmax) {
            Some(mut x) => {
                if x.mul_small(2) {
                    Some(x)
                } else {
                    None
                }
            }
            None => None,
        };
        let certified = match lhs {
            Some(x) => x.cmp(&m) == Ordering::Less,
            None => false,
        };
        if !certified {
            self.certfail += 1;
            return false;
        }
        let (r, t, i) = match eea_stop(&m, &c, &ymax, &wmax) {
            Some(x) => x,
            None => {
                self.hist[tp] += 1;
                self.histidx[tp] += idx as u64;
                return true; // |t_i| > Wmax: no solution under this node
            }
        };
        let mut cand = i % 2 == 1 && t.cmp(&wmax) != Ordering::Greater;
        if cand {
            if tp == 0 {
                cand = t.bits() == 1; // t = 1
            } else {
                // t = X^2, X a product of primes > B: t = 1 mod 8, nonzero square modulo small primes
                if t.d[0] & 7 != 1 {
                    cand = false;
                }
                for &q in &[3u64, 5, 7, 11, 13, 17, 19, 23] {
                    if !cand || q > self.pr[idx - 1] {
                        break;
                    }
                    let x = t.rem_small(q);
                    let mut sq = false;
                    for y in 1..q {
                        if y * y % q == x {
                            sq = true;
                        }
                    }
                    if !sq {
                        cand = false;
                    }
                }
            }
        }
        if self.dump > 0 {
            self.dump -= 1;
            println!(
                "LEAF B={} tp={} tq={} i={} S={:?} K={:?} ymax={} wmax={} r={} t={}",
                self.pr[idx - 1],
                tp,
                tq,
                i,
                self.s.iter().map(|&j| self.pr[j]).collect::<Vec<u64>>(),
                ps,
                ymax.to_dec(),
                wmax.to_dec(),
                r.to_dec(),
                t.to_dec()
            );
        }
        self.hist[tp] += 1;
        self.histidx[tp] += idx as u64;
        if cand {
            self.cands += 1;
            println!(
                "CAND tp={} tq={} i={} S={:?} K={:?} r={} t={}",
                tp,
                tq,
                i,
                self.s.iter().map(|&j| self.pr[j]).collect::<Vec<u64>>(),
                ps,
                r.to_dec(),
                t.to_dec()
            );
        }
        true
    }

    fn dfs(&mut self, idx: usize) {
        if self.abort {
            return;
        }
        self.nodes += 1;
        if self.nodes & 0xFFFFF == 0 {
            let el = self.t0.elapsed().as_secs_f64();
            if el > self.tlim || std::path::Path::new("STOP").exists() {
                self.abort = true;
                return;
            }
            if el - self.lastprint > 60.0 {
                self.lastprint = el;
                eprintln!(
                    "PROGRESS t={:.0}s split={} nodes={} leaves={} cands={} certfail={}",
                    el, self.splitcnt, self.nodes, self.leaves, self.cands, self.certfail
                );
            }
        }
        if self.s.len() < 10 && self.pr[idx] > self.hpcap {
            self.pruned += 1;
            return;
        }
        if !self.feasible(idx) {
            self.pruned += 1;
            return;
        }
        if idx > self.maxidx {
            self.maxidx = idx;
        }
        if idx == self.split {
            self.splitcnt += 1;
            let id = self.splitcnt - 1;
            if id % self.nsh != self.sh || id < self.start {
                return;
            }
        }
        if idx >= self.split && self.try_leaf(idx) {
            self.leaves += 1;
            self.sumleafidx += idx as u64;
            return;
        }
        assert!(idx + 70 < self.pr.len());
        let forced = if idx < self.pre.len() { self.pre[idx] } else { b'*' };
        let (u, d, l) = (self.up[idx], self.dn[idx], self.lg[idx]);
        let qok = self.s.len() < 10 || *self.nst.last().unwrap() % self.pr[idx] as u128 != 0;
        if (forced == b'*' || forced == b'Q') && self.k.len() < 50 && idx > 0 && qok {
            self.k.push(idx);
            self.ak_up += u;
            self.ak_dn += d;
            self.lgm += l;
            self.dfs(idx + 1);
            self.lgm -= l;
            self.ak_up -= u;
            self.ak_dn -= d;
            self.k.pop();
            if self.zvalid > self.k.len() {
                self.zvalid = self.k.len();
            }
        }
        if (forced == b'*' || forced == b'P') && self.s.len() < 10 {
            self.s.push(idx);
            self.as_up += u;
            self.as_dn += d;
            self.lgds += l;
            let p128 = self.pr[idx] as u128;
            let (dl, nl) = (*self.dst.last().unwrap(), *self.nst.last().unwrap());
            let nn = nl.checked_mul(p128).and_then(|x| x.checked_add(dl)).expect("N(S) overflows u128");
            self.dst.push(dl.checked_mul(p128).expect("D(S) overflows u128"));
            self.nst.push(nn);
            self.zvalid = 0;
            let mut okn = true;
            if self.s.len() == 10 {
                for a in 0..self.k.len() {
                    if nn % self.pr[self.k[a]] as u128 == 0 {
                        okn = false;
                        break;
                    }
                }
            }
            if okn {
                self.dfs(idx + 1);
            } else {
                self.nkill += 1;
            }
            self.lgds -= l;
            self.as_up -= u;
            self.as_dn -= d;
            self.s.pop();
            self.dst.pop();
            self.nst.pop();
            self.zvalid = 0;
        }
        if (forced == b'*' || forced == b'O') && idx >= self.forcen {
            self.dfs(idx + 1);
        }
    }
}

fn selftest() {
    // positive recovery: plant (Y, X^2), build residues, reconstruct
    let primes: Vec<u64> = (3..2000u64).filter(|&n| (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)).collect();
    let mut seed = 12345u64;
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize
    };
    let mut okc = 0;
    for _ in 0..2000 {
        let nk = 25 + rnd() % 20;
        let ps: Vec<u64> = primes[..nk].to_vec();
        let nt = rnd() % 3;
        let ni = 1 + rnd() % 6;
        let mut x = Big::from_u64(1);
        let mut y = Big::from_u64(1 + (rnd() % 1000) as u64 * 2);
        for _ in 0..nt {
            x.mul_small(primes[nk + rnd() % 200]);
        }
        for _ in 0..ni {
            y.mul_small(primes[nk + rnd() % 200]);
        }
        let w = x.mul(&x).unwrap();
        let mut res = vec![0u64; nk];
        let mut coprime = true;
        for a in 0..nk {
            let p = ps[a];
            let wm = w.rem_small(p);
            let ym = y.rem_small(p);
            if wm == 0 || ym == 0 {
                coprime = false;
                break;
            }
            res[a] = ym * inv_small(wm, p) % p;
        }
        if !coprime {
            continue;
        }
        let (c, m) = crt(&ps, &res);
        let mut lhs = y.mul(&w).unwrap();
        lhs.mul_small(2);
        if lhs.cmp(&m) != Ordering::Less {
            continue;
        }
        let (r, t, i) = eea(&m, &c, &y);
        // (y, w) need not be coprime in this synthetic test; compare cross products
        let a1 = r.mul(&w).unwrap();
        let a2 = y.mul(&t).unwrap();
        assert!(a1.cmp(&a2) == Ordering::Equal && i % 2 == 1, "selftest failed");
        okc += 1;
    }
    println!("SELFTEST ok: {} planted pairs recovered", okc);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 2 || a[1] == "selftest" {
        selftest();
        return;
    }
    // args: pre split nsh sh start tlim hbits margin dump
    let tracefile = if a[1] == "trace" { Some(a[2].clone()) } else { None };
    let a: Vec<String> = if tracefile.is_some() {
        vec!["x".into(), "".into(), "1".into(), "1".into(), "0".into(), "0".into(), "1e9".into(), a[3].clone(), a[4].clone(), "0".into()]
    } else {
        a
    };
    let pre: Vec<u8> = a[1].bytes().collect();
    let split: usize = a[2].parse().unwrap();
    let nsh: u64 = a[3].parse().unwrap();
    let sh: u64 = a[4].parse().unwrap();
    let start: u64 = a[5].parse().unwrap();
    let tlim: f64 = a[6].parse().unwrap();
    let hbits: u32 = a[7].parse().unwrap();
    let margin: f64 = a[8].parse().unwrap();
    let dump: u64 = a[9].parse().unwrap();
    assert!(split >= pre.len() && split >= 1);
    let pr: Vec<u64> = (2..30000u64).filter(|&n| (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)).collect();
    let one: u128 = 1u128 << FP;
    let up: Vec<u128> = pr.iter().map(|&p| (one + p as u128 - 1) / p as u128).collect();
    let dn: Vec<u128> = pr.iter().map(|&p| one / p as u128).collect();
    let mut psup = vec![0u128; pr.len() + 1];
    for i in 0..pr.len() {
        psup[i + 1] = psup[i] + up[i];
    }
    let lg: Vec<f64> = pr.iter().map(|&p| (p as f64).log2()).collect();
    let hcap: u64 = if hbits >= 64 { u64::MAX } else { (1u64 << hbits) - 1 };
    let mut st = St {
        pr,
        up,
        dn,
        psup,
        lg,
        s: Vec::new(),
        k: Vec::new(),
        as_up: 0,
        as_dn: 0,
        ak_up: 0,
        ak_dn: 0,
        lgm: 0.0,
        lgds: 0.0,
        pre,
        split,
        nsh,
        sh,
        start,
        splitcnt: 0,
        hcap,
        margin,
        invz: (one + Z0 - 1) / Z0,
        nodes: 0,
        leaves: 0,
        cands: 0,
        certfail: 0,
        pruned: 0,
        maxidx: 0,
        sumleafidx: 0,
        t0: Instant::now(),
        tlim,
        abort: false,
        dump,
        lastprint: 0.0,
        countonly: std::env::var("COUNT").is_ok(),
        nkill: 0,
        hist: [0; 11],
        truth: None,
        tracechk: 0,
        histidx: [0; 11],
        plg: Vec::new(),
        dst: vec![1],
        nst: vec![0],
        zs: vec![Big::zero(); 64],
        ms: vec![Big::from_u64(1); 64],
        zvalid: 0,
        oldb: std::env::var("OLDB").is_ok(),
        invt: Vec::new(),
        m4: std::env::var("M4").is_ok(),
        chk: std::env::var("CHK").is_ok(),
        nchk: 0,
        tightwin: 0,
        forcen: match std::env::var("FORCEN") { Ok(s) => s.parse::<usize>().unwrap(), Err(_) => 0 },
        hpcap: match std::env::var("HP") { Ok(s) => (1u64 << s.parse::<u32>().unwrap()) - 1, Err(_) => u64::MAX },
    };
    st.invt = vec![Vec::new(); 1024];
    for &p in st.pr.iter().filter(|&&p| p < 1024) {
        let mut t = vec![0u16; p as usize];
        for a in 1..p {
            t[a as usize] = inv_small(a, p) as u16;
        }
        st.invt[p as usize] = t;
    }
    st.plg = vec![0.0; st.pr.len() + 1];
    for i in 0..st.pr.len() {
        st.plg[i + 1] = st.plg[i] + st.lg[i];
    }
    if let Some(file) = tracefile {
        let txt = std::fs::read_to_string(file).unwrap();
        let (mut nok, mut nleaf_tp0, mut nleaf_tp) = (0u64, 0u64, 0u64);
        for line in txt.lines() {
            let parts: Vec<&str> = line.trim().split(';').collect();
            if parts.len() != 3 {
                continue;
            }
            let f: Vec<u64> = parts[0].split(',').map(|x| x.trim().parse().unwrap()).collect();
            let q: Vec<u64> = parts[1].split(',').map(|x| x.trim().parse().unwrap()).collect();
            let r: u64 = parts[2].trim().parse().unwrap();
            // split1150full: also accepts |Q| = 50 primes with r = 1 (no tail of Q), for configurations whose large prime lies in F
            assert!(f.len() == 10 && ((q.len() == 49 && r > 29999) || (q.len() == 50 && r == 1)));
            st.s.clear();
            st.k.clear();
            st.as_up = 0;
            st.as_dn = 0;
            st.ak_up = 0;
            st.ak_dn = 0;
            st.lgm = 0.0;
            st.lgds = 0.0;
            let mut idx = 0usize;
            loop {
                assert!(!(st.s.len() < 10 && st.pr[idx] > st.hpcap), "TRACE: HP prune hit");
                assert!(st.feasible(idx), "TRACE: feasible() rejected a mass-consistent configuration at prime {} : {}", st.pr[idx], line);
                let mut tx = Big::from_u64(1);
                for &x in &f {
                    if x >= st.pr[idx] {
                        assert!(tx.mul_small(x));
                    }
                }
                let mut ti = Big::from_u64(r);
                for &x in &q {
                    if x >= st.pr[idx] {
                        assert!(ti.mul_small(x));
                    }
                }
                st.truth = Some((tx, ti));
                if idx >= 1 && st.try_leaf(idx) {
                    if st.s.len() == 10 {
                        nleaf_tp0 += 1;
                    } else {
                        nleaf_tp += 1;
                    }
                    break;
                }
                let p = st.pr[idx];
                let (u, d, l) = (st.up[idx], st.dn[idx], st.lg[idx]);
                if f.contains(&p) {
                    st.s.push(idx);
                    st.as_up += u;
                    st.as_dn += d;
                    st.lgds += l;
                } else if q.contains(&p) {
                    st.k.push(idx);
                    st.ak_up += u;
                    st.ak_dn += d;
                    st.lgm += l;
                }
                idx += 1;
            }
            nok += 1;
        }
        println!("TRACE ok: {} configurations reached a leaf (complete core {}, incomplete core {}), {} bound checks, no violation", nok, nleaf_tp0, nleaf_tp, st.tracechk);
        return;
    }
    st.dfs(0);
    let el = st.t0.elapsed().as_secs_f64();
    println!(
        "{} pre={} split={} shard={}/{} start={} hbits={} margin={} t={:.1}s splitnodes={} nodes={} pruned={} leaves={} cands={} certfail={} nkill={} maxprime={} meanleafprime_idx={:.1}",
        if st.abort { "INCOMPLETE" } else { "DONE" },
        a[1],
        split,
        sh,
        nsh,
        start,
        hbits,
        margin,
        el,
        st.splitcnt,
        st.nodes,
        st.pruned,
        st.leaves,
        st.cands,
        st.certfail,
        st.nkill,
        st.pr[st.maxidx],
        if st.leaves > 0 { st.sumleafidx as f64 / st.leaves as f64 } else { 0.0 }
    );
    for tp in 0..11 {
        if st.hist[tp] > 0 {
            println!("HIST tp={} leaves={} meanidx={:.1}", tp, st.hist[tp], st.histidx[tp] as f64 / st.hist[tp] as f64);
        }
    }
    println!("AUX tightwin={} chk={} oldb={}", st.tightwin, st.nchk, st.oldb);
    if st.abort {
        println!("RESUME from split node {}", st.splitcnt - 1);
    }
}
