// cf1 (split1348, 2026-12-12): the split 13+48 at level 61, case "one large prime", by continued fractions.
//
// Setting.  |U| = 61, U = P u Q, |P| = 13, |Q| = 48, sigma(P) sigma(Q) = 1, i.e. N(P) = D(Q), N(Q) = D(P)
// (D = product, N = D sigma).  2 is in P (parity), z = max P >= Z0 = 19,594,951 (bounds.gp), at most two primes of U
// exceed 3000 (T58 + 3/3001 < 2), every prime <= 167 is in U (cor:l61n167).
// One-large-prime case: U = W u {z}, W = 60 primes <= 3000 (so W contains the 39 primes <= 167), A = P \ {z}, |A| = 12,
// 2 in A, Q = W \ A.  Then N(Q) = D(A) z and N(P) = N(A) z + D(A) = D(Q), so with x = sigma(A), S = S(W):
//        x (S - x) = 1 - theta,   theta = D(A)^2 / D(W)                                   (convergent identity)
// and z = (D(W)/D(A) - D(A)) / N(A) >= Z1 ~ e^87.87 (bounds.gp), so S(W) > 2 - 1/Z1 (S(U) > 2).
// If S > 2 and r-, r+ are the roots of Y^2 - S Y + 1 (Delta0 = r+ - r- = sqrt(S^2-4)), x lies outside [r-, r+] and
// |x - r| <= theta / Delta0 for the nearer root r.  theta = y/z <= S/Z1 a priori, so x >= r- - S/(Z1 Delta0); hence
// O = A \ {2} (11 odd primes of W) has sigma(O) >= L' := r- - 1/2 - S/(Z1 Delta0), and a Lagrangian bound gives
// D(A) <= M_W (floating point with a margin of 1e-6 in the logarithm; rounding errors are below 1e-12).
// Premise (exact integers, s = isqrt(F^2 - 4 D^2) <= D Delta0):  s >= (2^20 + 2) M_W^4.  Then for q = D(A):
// |x - r| <= q^2/(D Delta0) < 1/(2 q^2), and x = N(A)/D(A) is in lowest terms (rigidity), so by Legendre it is a
// convergent p_n/q_n of r, and a_{n+1} + 2 > 1/(q^2 |x - r|) >= D Delta0 / q^4 >= 2^20 + 2: the next partial quotient
// is > 2^20.  So: expand both roots exactly (quadratic-irrational recurrence, integers only), and every convergent
// with q_n <= M_W whose next partial quotient is >= 2^20 goes to the exact test (factor q over W, 12 primes, 2 | q,
// p = N(q), z = (D(W)/q - q)/p integral, then N(P) = D(Q) and N(Q) = D(P) checked).  If the strong premise fails but
// s > 2 M_W^4, every convergent with q_n <= M_W goes to the exact test ("weak" family); otherwise the family is
// UNRESOLVED and logged.  Families with S(W) <= 2 are logged as SPECIAL (not treated here).
// Floating point: only in the bound M_W (see above).  Every kill is an exact integer decision.
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::io::{BufRead, Write};
use std::time::Instant;
mod fam;
mod two;

// ------------------------------------------------------------------------------------------------------------------
// fixed-size unsigned integers (8 x 64 bits), overflow asserted
const L: usize = 8;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct U([u64; L]);
impl U {
    const ZERO: U = U([0; L]);
    fn from_u64(x: u64) -> U {
        let mut a = [0u64; L];
        a[0] = x;
        U(a)
    }
    fn is_zero(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }
    fn bits(&self) -> u32 {
        for i in (0..L).rev() {
            if self.0[i] != 0 {
                return 64 * i as u32 + 64 - self.0[i].leading_zeros();
            }
        }
        0
    }
    fn cmpu(&self, o: &U) -> Ordering {
        for i in (0..L).rev() {
            if self.0[i] != o.0[i] {
                return self.0[i].cmp(&o.0[i]);
            }
        }
        Ordering::Equal
    }
    fn ge(&self, o: &U) -> bool {
        self.cmpu(o) != Ordering::Less
    }
    fn add(&self, o: &U) -> U {
        let mut r = [0u64; L];
        let mut c = 0u64;
        for i in 0..L {
            let (s1, c1) = self.0[i].overflowing_add(o.0[i]);
            let (s2, c2) = s1.overflowing_add(c);
            r[i] = s2;
            c = c1 as u64 + c2 as u64;
        }
        assert!(c == 0, "U add overflow");
        U(r)
    }
    fn sub(&self, o: &U) -> U {
        let mut r = [0u64; L];
        let mut b = 0u64;
        for i in 0..L {
            let (s1, b1) = self.0[i].overflowing_sub(o.0[i]);
            let (s2, b2) = s1.overflowing_sub(b);
            r[i] = s2;
            b = b1 as u64 + b2 as u64;
        }
        assert!(b == 0, "U sub underflow");
        U(r)
    }
    fn mul_small(&self, m: u64) -> U {
        let mut r = [0u64; L];
        let mut c: u128 = 0;
        for i in 0..L {
            let t = self.0[i] as u128 * m as u128 + c;
            r[i] = t as u64;
            c = t >> 64;
        }
        assert!(c == 0, "U mul overflow");
        U(r)
    }
    // (self >> sh), low 128 bits
    fn shr128(&self, sh: u32) -> u128 {
        let li = (sh / 64) as usize;
        let bi = sh % 64;
        let g = |i: usize| if i < L { self.0[i] } else { 0 };
        let w0 = g(li) as u128 | ((g(li + 1) as u128) << 64);
        if bi == 0 {
            w0
        } else {
            (w0 >> bi) | ((g(li + 2) as u128) << (128 - bi))
        }
    }
    fn to_big(&self) -> BigUint {
        let mut v: Vec<u32> = Vec::with_capacity(2 * L);
        for i in 0..L {
            v.push(self.0[i] as u32);
            v.push((self.0[i] >> 32) as u32);
        }
        BigUint::from_slice(&v)
    }
    fn from_big(b: &BigUint) -> U {
        let d = b.to_u64_digits();
        assert!(d.len() <= L, "U from_big overflow");
        let mut a = [0u64; L];
        for (i, &x) in d.iter().enumerate() {
            a[i] = x;
        }
        U(a)
    }
}

fn primes_upto(n: u64) -> Vec<u64> {
    let mut s = vec![true; (n + 1) as usize];
    let mut v = Vec::new();
    for i in 2..=n as usize {
        if s[i] {
            v.push(i as u64);
            let mut j = i * i;
            while j <= n as usize {
                s[j] = false;
                j += i;
            }
        }
    }
    v
}

fn dn(v: &[u64]) -> (BigUint, BigUint) {
    let mut d = BigUint::one();
    let mut n = BigUint::zero();
    for &p in v {
        n = n * p + &d;
        d = d * p;
    }
    (d, n)
}

// ------------------------------------------------------------------------------------------------------------------
// continued fraction of the quadratic irrational (P0 + sqrt(disc)) / Q0, Q0 | disc - P0^2, disc not a square.
#[derive(Clone, Debug, PartialEq)]
enum Qt {
    S(u64),
    B(BigUint),
}
impl Qt {
    fn ge(&self, t: u64) -> bool {
        match self {
            Qt::S(a) => *a >= t,
            Qt::B(_) => true,
        }
    }
    fn big(&self) -> BigUint {
        match self {
            Qt::S(a) => BigUint::from(*a),
            Qt::B(b) => b.clone(),
        }
    }
}
fn to_qt(a: &BigInt) -> Qt {
    assert!(!a.is_negative(), "negative partial quotient");
    let b = a.to_biguint().unwrap();
    match b.to_u64() {
        Some(x) => Qt::S(x),
        None => Qt::B(b),
    }
}

#[derive(Default, Clone, Copy)]
struct CfStat {
    steps: u64,
    generic: u64,
    fallback: u64,
}

// Calls f(a_k) for k = 0, 1, ... until f returns false.  fast = false: every step by the generic formula
// Q' = (disc - P'^2)/Q in big integers (reference).  fast = true: generic steps until the complete quotient is reduced
// (0 < P <= s, s < P + Q, Q <= P + s), then Q' = Q_prev + a (P - P') in 512-bit fixed integers, with a big-integer
// step when the quotient may exceed 2^60.
fn cf_expand(disc: &BigInt, s: &BigUint, p0: BigInt, q0: BigInt, fast: bool, st: &mut CfStat, f: &mut dyn FnMut(&Qt) -> bool) {
    let sb = BigInt::from(s.clone());
    // all callers use (P0, Q0) = (+-F, +-2D) with disc = F^2 - 4D^2, so Q_{-1} = (disc - P0^2)/Q0 = -Q0 (the fast
    // path uses this; the reference path (fast = false) divides, and cfcheck compares the two)
    let mut qprev: BigInt = -q0.clone();
    let (mut p, mut q) = (p0, q0);
    let mut k = 0u64;
    loop {
        let a = if q.is_positive() { (&p + &sb).div_floor(&q) } else { (&p + &sb + BigInt::one()).div_floor(&q) };
        let pn = &a * &q - &p;
        let qn = if fast {
            &qprev + &a * (&p - &pn)
        } else {
            let (qn, r) = (disc - &pn * &pn).div_rem(&q);
            assert!(r.is_zero(), "Q does not divide disc - P^2");
            qn
        };
        k += 1;
        st.steps += 1;
        st.generic += 1;
        if !f(&to_qt(&a)) {
            return;
        }
        qprev = q;
        q = qn;
        p = pn;
        if fast && k >= 2 && p.is_positive() && q.is_positive() && qprev.is_positive() && p <= sb && sb < &p + &q && q <= &p + &sb {
            break;
        }
    }
    let su = U::from_big(s);
    let mut pu = U::from_big(&p.to_biguint().unwrap());
    let mut qu = U::from_big(&q.to_biguint().unwrap());
    let mut qpu = U::from_big(&qprev.to_biguint().unwrap());
    loop {
        let t = pu.add(&su);
        let (bt, bq) = (t.bits(), qu.bits());
        let (a, pn, qn);
        if bt > bq + 60 {
            st.fallback += 1;
            let (tb, qb) = (t.to_big(), qu.to_big());
            let (ab, rem) = tb.div_rem(&qb);
            let pnb = s - &rem;
            let d = BigInt::from(pu.to_big()) - BigInt::from(pnb.clone());
            let qnb = BigInt::from(qpu.to_big()) + BigInt::from(ab.clone()) * d;
            assert!(qnb.is_positive());
            pn = U::from_big(&pnb);
            qn = U::from_big(&qnb.to_biguint().unwrap());
            a = match ab.to_u64() {
                Some(x) => Qt::S(x),
                None => Qt::B(ab),
            };
        } else {
            let sh = bq.saturating_sub(64);
            let qh = qu.shr128(sh);
            let th = t.shr128(sh);
            let mut av = (th / (qh + 1)) as u64;
            let mut rem = t.sub(&qu.mul_small(av));
            while rem.ge(&qu) {
                rem = rem.sub(&qu);
                av += 1;
            }
            pn = su.sub(&rem);
            qn = if pu.ge(&pn) { qpu.add(&pu.sub(&pn).mul_small(av)) } else { qpu.sub(&pn.sub(&pu).mul_small(av)) };
            a = Qt::S(av);
        }
        assert!(!pn.is_zero() && !qn.is_zero(), "fast CF left the reduced range");
        st.steps += 1;
        if !f(&a) {
            return;
        }
        qpu = qu;
        qu = qn;
        pu = pn;
    }
}

// ------------------------------------------------------------------------------------------------------------------
// one family W (60 primes, sorted): bound, premise, both roots, flags, exact tests
const FLAG: u64 = 1 << 20;

#[derive(Default, Clone)]
struct Stat {
    fam: u64,
    special: u64,
    strong: u64,
    weak: u64,
    unres: u64,
    cf: CfStat,
    conv: u64,
    flagged: u64,
    stage: [u64; 8],
    surv: u64,
    min_margin: f64, // min over strong families of ln s - ln(2^20+2) - 4 ln M_W
    max_lnm: f64,
    min_s2: f64,
    hash: u64,
}
impl Stat {
    fn new() -> Stat {
        Stat { min_margin: 1e300, max_lnm: 0.0, min_s2: 1e300, ..Default::default() }
    }
    fn merge(&mut self, o: &Stat) {
        self.fam += o.fam;
        self.special += o.special;
        self.strong += o.strong;
        self.weak += o.weak;
        self.unres += o.unres;
        self.cf.steps += o.cf.steps;
        self.cf.generic += o.cf.generic;
        self.cf.fallback += o.cf.fallback;
        self.conv += o.conv;
        self.flagged += o.flagged;
        for i in 0..8 {
            self.stage[i] += o.stage[i];
        }
        self.surv += o.surv;
        self.min_margin = self.min_margin.min(o.min_margin);
        self.max_lnm = self.max_lnm.max(o.max_lnm);
        self.min_s2 = self.min_s2.min(o.min_s2);
        self.hash = self.hash.wrapping_add(o.hash);
    }
    fn line(&self) -> String {
        format!(
            "fam={} special={} strong={} weak={} unres={} steps={} generic={} fallback={} conv={} flagged={} stages={:?} surv={} min_margin={:.4} max_lnM={:.4} min_S-2={:.6e} h={:016x}",
            self.fam, self.special, self.strong, self.weak, self.unres, self.cf.steps, self.cf.generic, self.cf.fallback, self.conv, self.flagged,
            self.stage, self.surv, self.min_margin, self.max_lnm, self.min_s2, self.hash
        )
    }
}

fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

// Lagrangian upper bound for ln D(A), A = {2} u O, O = 11 odd primes of W with sigma(O) >= lp.
fn ln_bound(odd: &[u64], lp: f64) -> f64 {
    let lnv: Vec<f64> = odd.iter().map(|&p| (p as f64).ln()).collect();
    let inv: Vec<f64> = odd.iter().map(|&p| 1.0 / p as f64).collect();
    let mut best = f64::INFINITY;
    let mut buf: Vec<f64> = vec![0.0; odd.len()];
    for &lam in &[0.0, 1.0, 2.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0, 48.0, 64.0, 96.0, 128.0, 192.0, 256.0, 384.0, 512.0, 1024.0] {
        for i in 0..odd.len() {
            buf[i] = lnv[i] + lam * inv[i];
        }
        buf.select_nth_unstable_by(odd.len() - 11, |a, b| a.partial_cmp(b).unwrap());
        let top: f64 = buf[odd.len() - 11..].iter().sum();
        let b = top - lam * lp;
        if b < best {
            best = b;
        }
    }
    best + std::f64::consts::LN_2
}

struct Ctx {
    z1: BigUint,
    single: bool, // expand r+ only (r- = 1/r+)
    exact_ref: bool, // no u128 fast path for stages 0-2
    weak_all: bool, // test every convergent (validation mode)
}

// exact test of a convergent p/q as (N(A), D(A)) for the one-tail split; returns the stage reached (0..6) or a survivor
// stages 0-2 of exact_test in u128 (q < 2^128): Some(stage) if the convergent dies there, None otherwise
// (then exact_test decides).  Same stage as exact_test (EXACTREF=1 turns it off; compared on the slices).
fn stage_fast(w: &[u64], q: u128) -> Option<usize> {
    if q & 1 == 1 {
        return Some(0);
    }
    let mut r = q;
    let mut nf = 0;
    for &l in w {
        let l = l as u128;
        if r % l == 0 {
            r /= l;
            nf += 1;
            if r % l == 0 {
                return Some(1);
            }
        }
    }
    if r != 1 {
        return Some(1);
    }
    if nf != 12 {
        return Some(2);
    }
    None
}

fn exact_test(w: &[u64], d: &BigUint, p: &BigUint, q: &BigUint) -> (usize, Option<String>) {
    if q.is_odd() {
        return (0, None);
    }
    let mut r = q.clone();
    let mut fac: Vec<u64> = Vec::new();
    for &l in w {
        if (&r % l).is_zero() {
            r /= l;
            fac.push(l);
            if (&r % l).is_zero() {
                return (1, None);
            }
        }
    }
    if !r.is_one() {
        return (1, None);
    }
    if fac.len() != 12 {
        return (2, None);
    }
    let nq: BigUint = fac.iter().map(|&l| q / l).sum();
    if &nq != p {
        return (3, None);
    }
    let dq = d / q;
    if dq <= *q {
        return (4, None);
    }
    let zn = &dq - q;
    if !(&zn % p).is_zero() {
        return (4, None);
    }
    let z = &zn / p;
    // full two-cycle check: P = A u {z}, Q = W \ A
    let qs: Vec<u64> = w.iter().cloned().filter(|x| !fac.contains(x)).collect();
    let (dqq, nqq) = dn(&qs);
    let (da, na) = dn(&fac);
    let dp = &da * &z;
    let np = &na * &z + &da;
    if np != dqq || nqq != dp {
        return (5, None);
    }
    (6, Some(format!("SURVIVOR W={:?} A={:?} z={}", w, fac, z)))
}

// process one family; d, f = D(W), N(W)
fn do_family(w: &[u64], d: &BigUint, f: &BigUint, ctx: &Ctx, st: &mut Stat, surv: &mut Vec<String>) {
    st.fam += 1;
    let two_d = d * 2u32;
    if *f <= two_d {
        // S(W) <= 2 (S = 2 is impossible, but logged the same way)
        st.special += 1;
        surv.push(format!("SPECIAL S<=2 W={:?}", w));
        return;
    }
    let fm = f - &two_d;
    let disc_u = &fm * (f + &two_d);
    let s = disc_u.sqrt();
    if &s * &s == disc_u {
        st.unres += 1;
        surv.push(format!("UNRESOLVED square discriminant W={:?}", w));
        return;
    }
    let disc = BigInt::from(disc_u);
    // f64 quantities for the bound only
    let s2 = big_ratio(&fm, d);
    st.min_s2 = st.min_s2.min(s2);
    let delta0 = (s2 * (4.0 + s2)).sqrt();
    let z1f = ctx.z1.to_f64().unwrap();
    let rminus = (2.0 + s2 - delta0) / 2.0;
    let lp = rminus - 0.5 - (2.0 + s2) / (z1f * delta0) - 1e-9;
    let odd: Vec<u64> = w[1..].to_vec();
    let lnm = ln_bound(&odd, lp) + 1e-6;
    st.max_lnm = st.max_lnm.max(lnm);
    if lnm > 87.0 {
        st.unres += 1;
        surv.push(format!("UNRESOLVED bound too large lnM={} W={:?}", lnm, w));
        return;
    }
    let m: u128 = (lnm.exp() * (1.0 + 1e-12)).ceil() as u128 + 1;
    let mb = BigUint::from(m);
    let m4 = &mb * &mb * &mb * &mb;
    let strong = s >= &m4 * (FLAG + 2);
    let weak = strong || s > &m4 * 2u32;
    if !weak {
        st.unres += 1;
        surv.push(format!("UNRESOLVED premise fails lnM={} W={:?}", lnm, w));
        return;
    }
    let test_all = !strong || ctx.weak_all;
    if strong {
        st.strong += 1;
        let marg = big_ln(&s) - ((FLAG + 2) as f64).ln() - 4.0 * (m as f64).ln();
        st.min_margin = st.min_margin.min(marg);
    } else {
        st.weak += 1;
    }
    let fi = BigInt::from(f.clone());
    let di2 = BigInt::from(two_d.clone());
    if ctx.single {
        // r- = 1/r+ (product of the roots is 1), so CF(r-) = [0; CF(r+)]: the convergents of r- are 0/1 and q_n/p_n,
        // with the same next partial quotients.  One expansion of r+ gives both lists (same counts as two expansions).
        let (mut p1, mut q1, mut p2, mut q2) = (1u128, 0u128, 0u128, 1u128);
        let mut flags: Vec<(u128, u128, u8)> = Vec::new();
        let mut conv = 0u64;
        let mut first = true;
        cf_expand(&disc, &s, fi.clone(), di2.clone(), true, &mut st.cf, &mut |a: &Qt| {
            if first {
                // r- convergent 0/1, next quotient a_0(r+)
                conv += 1;
                if test_all || a.ge(FLAG) {
                    flags.push((0, 1, 1));
                }
                first = false;
            }
            if q1 >= 1 {
                // r+ convergent p1/q1 (if q1 <= m) and r- convergent q1/p1 (if p1 <= m), next quotient a
                if q1 <= m {
                    conv += 1;
                    if test_all || a.ge(FLAG) {
                        flags.push((p1, q1, 0));
                    }
                }
                if p1 <= m {
                    conv += 1;
                    if test_all || a.ge(FLAG) {
                        flags.push((q1, p1, 1));
                    }
                }
            }
            let av = match a {
                Qt::S(x) => *x as u128,
                Qt::B(_) => return false,
            };
            let qn = match av.checked_mul(q1).and_then(|x| x.checked_add(q2)) {
                Some(x) if x <= m => x,
                _ => return false,
            };
            let pn = av.checked_mul(p1).and_then(|x| x.checked_add(p2)).expect("p overflow");
            p2 = p1;
            q2 = q1;
            p1 = pn;
            q1 = qn;
            true
        });
        st.conv += conv;
        for (p, q, root) in flags {
            st.flagged += 1;
            st.hash = st.hash.wrapping_add(mix(q as u64 ^ (q >> 64) as u64 ^ (root as u64) << 63));
            let (stg, sv) = match if ctx.exact_ref { None } else { stage_fast(w, q) } {
                Some(s) => (s, None),
                None => exact_test(w, d, &BigUint::from(p), &BigUint::from(q)),
            };
            st.stage[stg] += 1;
            if let Some(x) = sv {
                st.surv += 1;
                surv.push(x);
            }
        }
        return;
    }
    for root in 0..2 {
        let (p0, q0) = if root == 0 { (fi.clone(), di2.clone()) } else { (-fi.clone(), -di2.clone()) };
        let (mut p1, mut q1, mut p2, mut q2) = (1u128, 0u128, 0u128, 1u128);
        let mut flags: Vec<(u128, u128)> = Vec::new();
        let mut conv = 0u64;
        cf_expand(&disc, &s, p0, q0, true, &mut st.cf, &mut |a: &Qt| {
            if q1 >= 1 {
                conv += 1;
                if test_all || a.ge(FLAG) {
                    flags.push((p1, q1));
                }
            }
            let av = match a {
                Qt::S(x) => *x as u128,
                Qt::B(_) => return false,
            };
            let qn = match av.checked_mul(q1).and_then(|x| x.checked_add(q2)) {
                Some(x) if x <= m => x,
                _ => return false,
            };
            let pn = av.checked_mul(p1).and_then(|x| x.checked_add(p2)).expect("p overflow");
            p2 = p1;
            q2 = q1;
            p1 = pn;
            q1 = qn;
            true
        });
        st.conv += conv;
        for (p, q) in flags {
            st.flagged += 1;
            st.hash = st.hash.wrapping_add(mix(q as u64 ^ (q >> 64) as u64 ^ (root as u64) << 63));
            let (stg, sv) = match if ctx.exact_ref { None } else { stage_fast(w, q) } {
                Some(s) => (s, None),
                None => exact_test(w, d, &BigUint::from(p), &BigUint::from(q)),
            };
            st.stage[stg] += 1;
            if let Some(x) = sv {
                st.surv += 1;
                surv.push(x);
            }
        }
    }
}

pub fn big_ratio(a: &BigUint, b: &BigUint) -> f64 {
    // a/b in f64 (both may be huge)
    let sh = (b.bits() as i64 - 900).max(0) as usize;
    (a >> sh).to_f64().unwrap() / (b >> sh).to_f64().unwrap()
}
fn big_ln(a: &BigUint) -> f64 {
    let sh = (a.bits() as i64 - 100).max(0) as u64;
    (a >> sh as usize).to_f64().unwrap().ln() + sh as f64 * std::f64::consts::LN_2
}

// ------------------------------------------------------------------------------------------------------------------
// enumeration: W = (primes <= 167) u X, X = 21 primes in (167, 3000] with sigma(X) > e0' = 2 - T167 - 1/Z1 (exact).
// Fixed point E = 2^100 with ceilings: prune when the largest possible sum of ceilings is <= floor(e0' E).
const KB: u32 = 100;
struct Enum {
    pool: Vec<u64>,
    up: Vec<u128>,
    ps: Vec<u128>,
    tlo: u128,
    small: Vec<u64>,
    d0: U,
    f0: U,
}
fn mk_enum(z1: &BigUint) -> Enum {
    let pr = primes_upto(3000);
    let small: Vec<u64> = pr.iter().cloned().filter(|&p| p <= 167).collect();
    assert!(small.len() == 39);
    let pool: Vec<u64> = pr.iter().cloned().filter(|&p| p > 167).collect();
    let e: u128 = 1u128 << KB;
    let up: Vec<u128> = pool.iter().map(|&p| (e + p as u128 - 1) / p as u128).collect();
    let mut ps = vec![0u128; pool.len() + 1];
    for i in 0..pool.len() {
        ps[i + 1] = ps[i] + up[i];
    }
    // e0' = 2 - n0/d0 - 1/Z1 ; tlo = floor(e0' E)
    let (d0b, n0b) = dn(&small);
    let num: BigInt = (BigInt::from(d0b.clone()) * 2 - BigInt::from(n0b.clone())) * BigInt::from(z1.clone()) - BigInt::from(d0b.clone());
    let den: BigInt = BigInt::from(d0b.clone()) * BigInt::from(z1.clone());
    let tlo = (num * BigInt::from(e)).div_floor(&den).to_u128().unwrap();
    Enum { pool, up, ps, tlo, small, d0: U::from_big(&d0b), f0: U::from_big(&n0b) }
}

// DFS; leaves call cb(X indices, D, F).  Nodes at depth DJ are numbered in DFS order; only those with
// number % njobs == job are expanded (all if njobs == 1).
const DJ: usize = 19;
struct Dfs<'a> {
    en: &'a Enum,
    job: u64,
    njobs: u64,
    node: u64,
    cur: Vec<usize>,
    stop: bool,
    t3: usize, // primes = 3 mod 4 in X
}
impl<'a> Dfs<'a> {
    fn rec(&mut self, i: usize, left: usize, s: u128, d: U, f: U, cb: &mut dyn FnMut(&[usize], &U, &U, usize)) {
        if self.stop {
            return;
        }
        if self.cur.len() == DJ {
            let nd = self.node;
            self.node += 1;
            if nd % self.njobs != self.job {
                return;
            }
            if nd % 64 == 0 && std::path::Path::new("STOP").exists() {
                self.stop = true;
                return;
            }
        }
        if left == 0 {
            cb(&self.cur, &d, &f, self.t3);
            return;
        }
        let en = self.en;
        let n = en.pool.len();
        let mut j = i;
        while j + left <= n {
            if s + en.ps[j + left] - en.ps[j] <= en.tlo {
                break;
            }
            let p = en.pool[j];
            self.cur.push(j);
            if p % 4 == 3 {
                self.t3 += 1;
            }
            self.rec(j + 1, left - 1, s + en.up[j], d.mul_small(p), f.mul_small(p).add(&d), cb);
            if p % 4 == 3 {
                self.t3 -= 1;
            }
            self.cur.pop();
            j += 1;
        }
    }
}

fn t3_small(small: &[u64]) -> usize {
    small.iter().filter(|&&p| p % 4 == 3).count()
}

fn read_z1() -> BigUint {
    let p = std::env::var("Z1FILE").unwrap_or("Z1.txt".to_string());
    let s = std::fs::read_to_string(&p).expect("Z1.txt (from bounds.gp)");
    s.trim().parse::<BigUint>().unwrap()
}

// run one job: every family in it; returns stats, survivor lines, and whether it was stopped
fn run_job(en: &Enum, ctx: &Ctx, job: u64, njobs: u64, mod4: bool) -> (Stat, Vec<String>, bool, u64) {
    let mut st = Stat::new();
    let mut sv: Vec<String> = Vec::new();
    let t3s = t3_small(&en.small);
    let mut dfs = Dfs { en, job, njobs, node: 0, cur: Vec::new(), stop: false, t3: 0 };
    let mut skipped = 0u64;
    dfs.rec(0, 21, 0, en.d0, en.f0, &mut |cur, d, f, t3| {
        // law mod 4 (prop:onemodfour): t_W + [z = 3 mod 4] = 2 mod 4, so t_W mod 4 in {1, 2}
        if mod4 {
            let t = (t3s + t3) % 4;
            if t == 0 || t == 3 {
                skipped += 1;
                return;
            }
        }
        let mut w: Vec<u64> = en.small.clone();
        for &j in cur {
            w.push(en.pool[j]);
        }
        let (db, fb) = (d.to_big(), f.to_big());
        // exact: S(W) > 2 - 1/Z1  <=>  F Z1 > D (2 Z1 - 1)
        if &fb * &ctx.z1 <= &db * (&ctx.z1 * 2u32 - 1u32) {
            return; // not a family (only possible within the fixed-point rounding)
        }
        do_family(&w, &db, &fb, ctx, &mut st, &mut sv);
    });
    (st, sv, dfs.stop, skipped)
}

// ------------------------------------------------------------------------------------------------------------------
// gate59: reproduce e4b.gp (cfbound) with this CF engine: for each 59-family of fam_alive.txt and both roots, the
// convergents with q <= sqrtint(W): count q | W, q > 1 and p = q', and integral splits.
fn gate59(path: &str) {
    let small: Vec<u64> = primes_upto(167);
    let f = std::fs::File::open(path).expect("fam_alive.txt");
    let (mut nd, mut nh, mut ni, mut nf) = (0u64, 0u64, 0u64, 0u64);
    let mut st = CfStat::default();
    let t0 = Instant::now();
    for line in std::io::BufReader::new(f).lines() {
        let line = line.unwrap();
        let t = line.trim().trim_start_matches('[').trim_end_matches(']');
        let mut w = small.clone();
        w.extend(t.split(',').map(|x| x.trim().parse::<u64>().unwrap()));
        assert!(w.len() == 59);
        nf += 1;
        let (d, fw) = dn(&w);
        assert!(fw > &d * 2u32);
        let disc_u = &fw * &fw - &d * &d * 4u32;
        let s = disc_u.sqrt();
        assert!(&s * &s != disc_u);
        let disc = BigInt::from(disc_u);
        let qm = d.sqrt();
        let fi = BigInt::from(fw.clone());
        let di = BigInt::from(d.clone());
        for root in 0..2 {
            let (p0, q0) = if root == 0 { (fi.clone(), &di * BigInt::from(2)) } else { (-fi.clone(), -(&di * BigInt::from(2))) };
            let (mut p1, mut q1, mut p2, mut q2) = (BigUint::one(), BigUint::zero(), BigUint::zero(), BigUint::one());
            cf_expand(&disc, &s, p0, q0, true, &mut st, &mut |a: &Qt| {
                let ab = a.big();
                let pn = &ab * &p1 + &p2;
                let qn = &ab * &q1 + &q2;
                p2 = std::mem::replace(&mut p1, pn);
                q2 = std::mem::replace(&mut q1, qn);
                if q1 > qm {
                    return false;
                }
                if (&d % &q1).is_zero() {
                    nd += 1;
                    if q1 > BigUint::one() {
                        // q' for squarefree q | W
                        let qp: BigUint = w.iter().filter(|&&l| (&q1 % l).is_zero()).map(|&l| &q1 / l).sum();
                        if p1 == qp {
                            nh += 1;
                            let g = &d / &q1;
                            let gn = BigInt::from(fw.clone()) - BigInt::from(&g * &p1);
                            let qi = BigInt::from(q1.clone());
                            assert!((&gn % &qi).is_zero(), "g1 not integral");
                            let g1 = &gn / &qi;
                            let gi = BigInt::from(g.clone());
                            let pi = BigInt::from(p1.clone());
                            let dt = &gi * &qi - &g1 * &pi;
                            if !dt.is_zero() && ((&qi * &qi + &gi * &pi) % &dt).is_zero() && ((&gi * &gi + &g1 * &qi) % &dt).is_zero() {
                                ni += 1;
                                println!("INTEGRAL family {} q={}", nf, q1);
                            }
                        }
                    }
                }
                true
            });
        }
    }
    println!(
        "GATE59 families {}  q|W convergents {}  hits p=q' {}  integral splits {}  (cf steps {}, generic {}, fallback {}) t={:.1}s",
        nf, nd, nh, ni, st.steps, st.generic, st.fallback, t0.elapsed().as_secs_f64()
    );
}

// ------------------------------------------------------------------------------------------------------------------
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        mix(self.0)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// sample families: every k-th family of job 0 of 1 (deterministic)
fn sample_families(en: &Enum, z1: &BigUint, every: u64, max: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::new();
    let mut cnt = 0u64;
    // a slice of the tree: depth-DJ nodes = 0 mod 97 (job 0 of 97), then every k-th family
    let mut dfs = Dfs { en, job: 0, njobs: 97, node: 0, cur: Vec::new(), stop: false, t3: 0 };
    let mut done = false;
    dfs.rec(0, 21, 0, en.d0, en.f0, &mut |cur, d, f, _| {
        if done {
            return;
        }
        let (db, fb) = (d.to_big(), f.to_big());
        if &fb * z1 <= &db * (z1 * 2u32 - 1u32) {
            return;
        }
        cnt += 1;
        if cnt % every == 0 {
            let mut w = en.small.clone();
            for &j in cur {
                w.push(en.pool[j]);
            }
            out.push(w);
            if out.len() >= max {
                done = true;
            }
        }
    });
    out
}

// cfcheck: fast engine = reference engine (all-generic big-integer steps), first NQ partial quotients, both roots
fn cfcheck(fams: &[Vec<u64>], nq: usize) {
    let mut tot = 0u64;
    let mut st = CfStat::default();
    let mut st2 = CfStat::default();
    for w in fams {
        let (d, f) = dn(w);
        let disc_u = &f * &f - &d * &d * 4u32;
        let s = disc_u.sqrt();
        let disc = BigInt::from(disc_u);
        for root in 0..2 {
            let fi = BigInt::from(f.clone());
            let di = BigInt::from(d.clone()) * BigInt::from(2);
            let (p0, q0) = if root == 0 { (fi, di) } else { (-fi, -di) };
            let mut a1: Vec<Qt> = Vec::new();
            let mut a2: Vec<Qt> = Vec::new();
            cf_expand(&disc, &s, p0.clone(), q0.clone(), true, &mut st, &mut |a| {
                a1.push(a.clone());
                a1.len() < nq
            });
            cf_expand(&disc, &s, p0, q0, false, &mut st2, &mut |a| {
                a2.push(a.clone());
                a2.len() < nq
            });
            assert!(a1 == a2, "CF mismatch W={:?} root={}", w, root);
            tot += a1.len() as u64;
        }
    }
    println!("CFCHECK ok: {} families x 2 roots, {} partial quotients identical (fast: generic {} fallback {})", fams.len(), tot, st.generic, st.fallback);
}

// planted: W from the sample, A = {2} u 11 random odd primes of W; S' := x + (1 - theta)/x with x = N(A)/D(A),
// theta = D(A)^2/D(W), i.e. S' = F'/D' with D' = a n D(W), F' = n^2 D(W) + a^2 (D(W) - a^2).  Then x(S' - x) = 1 - theta
// exactly; whenever s' >= (2^20+2) a^4 the engine must list q = a with next quotient >= 2^20.
fn planted(fams: &[Vec<u64>], cnt: usize) {
    let mut rng = Rng(13481348);
    let (mut ok, mut skip, mut tried) = (0, 0, 0);
    let mut st = CfStat::default();
    while ok < cnt {
        tried += 1;
        let w = &fams[rng.below(fams.len() as u64) as usize];
        let mut a: Vec<u64> = vec![2];
        while a.len() < 12 {
            let p = w[1 + rng.below(59) as usize];
            if !a.contains(&p) {
                a.push(p);
            }
        }
        a.sort();
        // D_w: a product of primes of W of about 330 + 4 log2 D(A) - 280 bits (so that D' = a n D_w fits in 512 bits
        // while the premise s' >= (2^20+2) a^4 still holds); the identity does not need D_w = D(W)
        let (da, na) = dn(&a);
        let need = 4 * da.bits() + if tried % 2 == 0 { 30 } else { 100 }; // odd: next quotient > 2^60 (big-integer step)
        let mut dw = BigUint::one();
        for &p in w.iter().rev() {
            if dw.bits() >= need { break; }
            dw *= p;
        }
        let dp = &da * &na * &dw;
        let fp = &na * &na * &dw + &da * &da * (&dw - &da * &da);
        if fp <= &dp * 2u32 || fp.bits() > 505 {
            skip += 1;
            continue;
        }
        let disc_u = &fp * &fp - &dp * &dp * 4u32;
        let s = disc_u.sqrt();
        // premise of the identity with D_w: D_w Delta' >= (2^20+2) a^4, and D_w Delta' = s'/(a n) up to rounding:
        // require s' >= (2^20+2) a^5 n (then D_w Delta' >= s'/(a n) >= (2^20+2) a^4)
        let a4 = &da * &da * &da * &da * &da * &na;
        if s < &a4 * (FLAG + 2) {
            skip += 1;
            continue;
        }
        let disc = BigInt::from(disc_u);
        let (fi, di) = (BigInt::from(fp.clone()), BigInt::from(dp.clone()) * BigInt::from(2));
        let target = da.to_u128().unwrap();
        let mut hit = 0;
        for root in 0..2 {
            let (p0, q0) = if root == 0 { (fi.clone(), di.clone()) } else { (-fi.clone(), -di.clone()) };
            let (mut p1, mut q1, mut p2, mut q2) = (1u128, 0u128, 0u128, 1u128);
            cf_expand(&disc, &s, p0, q0, true, &mut st, &mut |aq: &Qt| {
                if q1 == target && aq.ge(FLAG) && BigUint::from(p1) == na {
                    hit += 1;
                }
                let av = match aq {
                    Qt::S(x) => *x as u128,
                    Qt::B(_) => return false,
                };
                let qn = match av.checked_mul(q1).and_then(|x| x.checked_add(q2)) {
                    Some(x) if x <= target => x,
                    _ => return false,
                };
                let pn = av * p1 + p2;
                p2 = p1;
                q2 = q1;
                p1 = pn;
                q1 = qn;
                true
            });
        }
        assert!(hit == 1, "planted A={:?} not flagged (hits {})", a, hit);
        ok += 1;
    }
    println!("PLANTED ok: {} planted (W, A) flagged exactly once (tried {}, skipped {} with S'<=2 or premise false; fallback steps {})", ok, tried, skip, st.fallback);
}

// brute: small analogue of the whole one-tail decision.  W = 2 and n odd primes from a small pool (S(W) > 2 forced by
// taking few primes: use the first primes and k = |A|); every k-subset A containing 2 is checked by brute force for
// 2 sum_A <= ... no: we compare the set {A : x(S-x) = 1 - D(A)^2/D(W) has |x - r| < 1/(2 D(A)^2) and next quotient >= 2^20}
// is not testable directly; instead we check the two facts the method rests on, by brute force over all A:
// (i) for every A with 2 D(A)^4 < D(W) Delta0 *and* |x - r| <= D(A)^2/(D(W) Delta0) [the identity's consequence],
//     x is a convergent of r listed by the engine;  (ii) the engine's listing equals the convergents of the exact CF.
fn brute(cnt: usize) {
    // (i) in the form: all A with |x - r_near| < 1/(2 q^2) (Legendre's hypothesis) appear among the engine's convergents
    let _pr = primes_upto(400);
    let mut rng = Rng(4242);
    let (mut nin, mut nall) = (0u64, 0u64);
    let mut st = CfStat::default();
    for _ in 0..cnt {
        // W: 2, 3 and 16 random odd primes <= 400, need S(W) > 2: use 2,3,5,7 always + random others
        // small analogue: W = 2 and 17 distinct integers in [3, 24] (not necessarily prime; x is reduced to lowest
        // terms below), so that S(W) > 2 is reachable
        let mut w: Vec<u64> = vec![2];
        while w.len() < 18 {
            let p = 3 + rng.below(22);
            if !w.contains(&p) {
                w.push(p);
            }
        }
        w.sort();
        let (d, f) = dn(&w);
        if f <= &d * 2u32 {
            continue;
        }
        let disc_u = &f * &f - &d * &d * 4u32;
        let s = disc_u.sqrt();
        if &s * &s == disc_u {
            continue;
        }
        let disc = BigInt::from(disc_u.clone());
        // engine convergents (both roots), q up to D(W)
        let mut convs: HashSet<(BigUint, BigUint)> = HashSet::new();
        for root in 0..2 {
            let (p0, q0) = if root == 0 { (BigInt::from(f.clone()), BigInt::from(d.clone()) * 2) } else { (-BigInt::from(f.clone()), -BigInt::from(d.clone()) * 2) };
            let (mut p1, mut q1, mut p2, mut q2) = (BigUint::one(), BigUint::zero(), BigUint::zero(), BigUint::one());
            cf_expand(&disc, &s, p0, q0, true, &mut st, &mut |a: &Qt| {
                let ab = a.big();
                let pn = &ab * &p1 + &p2;
                let qn = &ab * &q1 + &q2;
                p2 = std::mem::replace(&mut p1, pn);
                q2 = std::mem::replace(&mut q1, qn);
                if q1 > d {
                    return false;
                }
                convs.insert((p1.clone(), q1.clone()));
                true
            });
        }
        // all subsets A (2 in A, any size 1..8) with |x - r| < 1/(2 q^2) for a root r: exact test via
        // the sign of (2 q^2 (p - r q))^2 - q^2 ... done as: x - r = (p/q) - r; r root of Y^2 - S Y + 1.
        // |p/q - r| < 1/(2q^2) for a root r  <=>  the interval (p/q - 1/(2q^2), p/q + 1/(2q^2)) contains a root
        // <=> g(lo) g(hi) < 0 or both roots inside, g(Y) = D Y^2 - F Y + D (exact rationals).
        let n = w.len();
        for mask in 0u64..(1u64 << (n - 1)) {
            if mask.count_ones() > 7 {
                continue;
            }
            let mut a: Vec<u64> = vec![2];
            for i in 1..n {
                if mask >> (i - 1) & 1 == 1 {
                    a.push(w[i]);
                }
            }
            let (q0, p0) = dn(&a);
            let g = q0.gcd(&p0);
            let (q, p) = (&q0 / &g, &p0 / &g);
            nall += 1;
            // g at Y = (2 p q +- 1)/(2 q^2): sign of D Y^2 - F Y + D, times (2q^2)^2
            let den = BigInt::from(&q * &q * 2u32);
            let g = |num: BigInt| -> BigInt { BigInt::from(d.clone()) * &num * &num - BigInt::from(f.clone()) * &num * &den + BigInt::from(d.clone()) * &den * &den };
            let c = BigInt::from(&p * &q * 2u32);
            let (glo, ghi) = (g(&c - 1), g(&c + 1));
            // g convex with g(vertex) < 0 (S > 2): a root lies in the open interval iff the signs differ, or both
            // ends are positive and the vertex F/(2D) lies strictly inside
            let two_d = BigInt::from(d.clone()) * 2;
            let fd = BigInt::from(f.clone()) * &den;
            let vin = &two_d * (&c - 1) < fd && fd < &two_d * (&c + 1);
            let contains = glo.sign() != ghi.sign() || (glo.is_positive() && ghi.is_positive() && vin);
            if contains {
                nin += 1;
                assert!(convs.contains(&(p.clone(), q.clone())), "Legendre case missed W={:?} A={:?}", w, a);
            }
        }
    }
    let _ = st;
    println!("BRUTE ok: {} subsets A of small analogues checked; {} satisfy Legendre's hypothesis, all listed as convergents by the engine", nall, nin);
}

// count: independent f64 recount of the families (different code: elements chosen from the largest reciprocal
// downwards, f64 sums, threshold exactly 2 - T167 in f64; exact if no family has |S(W) - 2| < 1e-12)
fn count_f64() {
    let pr = primes_upto(3000);
    let t167: f64 = pr.iter().filter(|&&p| p <= 167).map(|&p| 1.0 / p as f64).sum();
    let mut v: Vec<f64> = pr.iter().filter(|&&p| p > 167).map(|&p| 1.0 / p as f64).collect();
    v.reverse(); // ascending; the largest reciprocals are at the end
    let n = v.len();
    let mut pre = vec![0.0; n + 1]; // pre[k] = v[0] + .. + v[k-1]
    for k in 0..n {
        pre[k + 1] = pre[k] + v[k];
    }
    // choose indices j1 > j2 > ... ; with `left` still to choose below index `hi`, the best completion is v[hi-left..hi]
    fn rec(v: &[f64], pre: &[f64], hi: usize, left: usize, s: f64, lo: f64, c: &mut u64) {
        if left == 0 {
            if s > lo {
                *c += 1;
            }
            return;
        }
        let mut j = hi;
        while j >= left {
            let jj = j - 1; // candidate index
            let best = s + v[jj] + (pre[jj] - pre[jj + 1 - left]);
            if best <= lo - 1e-13 {
                break;
            }
            rec(v, pre, jj, left - 1, s + v[jj], lo, c);
            j -= 1;
        }
    }
    let t0 = Instant::now();
    let mut c = 0u64;
    rec(&v, &pre, n, 21, 0.0, 2.0 - t167, &mut c);
    println!("COUNT_F64 families (S(W) > 2, W containing all primes <= 167) = {} t={:.0}s", c, t0.elapsed().as_secs_f64());
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = if a.len() > 1 { a[1].as_str() } else { "help" };
    match mode {
        "gate59" => gate59(&a[2]),
        "count" => count_f64(),
        "count59" => {
            // f64 count (estimate only) of 59-sets W (all primes <= 167 and 20 in (167,3000]) with S(W) > 2 - delta
            let pr = primes_upto(3000);
            let t167: f64 = pr.iter().filter(|&&p| p <= 167).map(|&p| 1.0 / p as f64).sum();
            let v: Vec<f64> = pr.iter().filter(|&&p| p > 167).map(|&p| 1.0 / p as f64).collect();
            fn rec(v: &[f64], i: usize, left: usize, s: f64, lo: f64, pre: &[f64]) -> u64 {
                if left == 0 { return (s > lo) as u64; }
                let mut c = 0; let mut j = i;
                while j + left <= v.len() { if s + pre[j + left] - pre[j] <= lo { break; } c += rec(v, j + 1, left - 1, s + v[j], lo, pre); j += 1; }
                c
            }
            let mut pre = vec![0.0; v.len() + 1];
            for i in 0..v.len() { pre[i + 1] = pre[i] + v[i]; }
            for d in &a[2..] { let dl: f64 = d.parse().unwrap(); println!("COUNT59 delta={} count={}", dl, rec(&v, 0, 20, 0.0, 2.0 - t167 - dl, &pre)); }
        }
        "tree" => {
            // number of depth-DJ nodes and families (no CF): timing of the enumeration
            let z1 = read_z1();
            let en = mk_enum(&z1);
            let t0 = Instant::now();
            let mut dfs = Dfs { en: &en, job: 0, njobs: 1, node: 0, cur: Vec::new(), stop: false, t3: 0 };
            let (mut nl, mut nf) = (0u64, 0u64);
            let mut cls = [0u64; 4];
            let t3s = t3_small(&en.small);
            dfs.rec(0, 21, 0, en.d0, en.f0, &mut |_, d, f, t3| {
                nl += 1;
                let (db, fb) = (d.to_big(), f.to_big());
                if &fb * &z1 > &db * (&z1 * 2u32 - 1u32) {
                    nf += 1;
                    cls[(t3s + t3) % 4] += 1;
                }
            });
            println!("TREE nodes(depth {})={} leaves={} families={} classes t_W mod 4 = {:?} t={:.1}s", DJ, dfs.node, nl, nf, cls, t0.elapsed().as_secs_f64());
        }
        "job" => {
            // cf1 job J NJ MOD4 OUT : one job, appends lines to OUT (DONE at the end; nothing if stopped)
            let z1 = read_z1();
            let en = mk_enum(&z1);
            let ctx = Ctx { z1: z1.clone(), weak_all: std::env::var("WEAKALL").is_ok(), single: false, exact_ref: false };
            let job: u64 = a[2].parse().unwrap();
            let nj: u64 = a[3].parse().unwrap();
            let mod4 = a[4] == "1";
            let t0 = Instant::now();
            let (st, sv, stopped, skipped) = run_job(&en, &ctx, job, nj, mod4);
            let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&a[5]).unwrap();
            for s in &sv {
                writeln!(o, "{} job={}", s, job).unwrap();
            }
            if stopped {
                writeln!(o, "STOPPED job={}/{}", job, nj).unwrap();
            } else {
                writeln!(o, "JOB {}/{} mod4={} skipped_mod4={} {} t={:.1}s DONE", job, nj, mod4 as u8, skipped, st.line(), t0.elapsed().as_secs_f64()).unwrap();
            }
        }
        "selftest" => {
            let z1 = read_z1();
            let en = mk_enum(&z1);
            let every: u64 = a.get(2).map(|x| x.parse().unwrap()).unwrap_or(100003);
            let fams = sample_families(&en, &z1, every, 2000);
            println!("sample: {} families (every {}-th)", fams.len(), every);
            cfcheck(&fams, 400);
            planted(&fams, 10000);
            brute(60);
        }
        "weakcmp" => {
            // on sampled families: strong-mode flags vs weak mode (all convergents q <= M_W tested): same exact outcomes
            let z1 = read_z1();
            let en = mk_enum(&z1);
            let every: u64 = a[2].parse().unwrap();
            let fams = sample_families(&en, &z1, every, 100000);
            for wa in [false, true] {
                let ctx = Ctx { z1: z1.clone(), weak_all: wa, single: false, exact_ref: false };
                let mut st = Stat::new();
                let mut sv = Vec::new();
                let t0 = Instant::now();
                for w in &fams {
                    let (d, f) = dn(w);
                    do_family(w, &d, &f, &ctx, &mut st, &mut sv);
                }
                println!("WEAKCMP weak_all={} {} t={:.2}s", wa, st.line(), t0.elapsed().as_secs_f64());
                for s in sv.iter().take(5) {
                    println!("  {}", s);
                }
            }
        }
        "fam2" => {
            let t0 = Instant::now();
            let fs = two::families2();
            let n1 = fs.iter().filter(|f| f.s2 > -1.0 / two::U1 as f64 - 1e-12).count();
            let n1a = fs.iter().filter(|f| f.s2 > -1.0 / two::U1 as f64 - 1e-12 && f.t3 != 3).count();
            let mut cls = [0usize; 4];
            for f in &fs { cls[f.t3] += 1; }
            println!("FAM2 families S(W) > 2 - 1/3001 - 1/ZB: {} classes {:?}; with S(W) > 2 - 1/U1 - 1e-12: {} (t_W != 3: {}) t={:.1}s", fs.len(), cls, n1, n1a, t0.elapsed().as_secs_f64());
            if a.len() > 2 {
                let mut o = std::fs::File::create(&a[2]).unwrap();
                for f in &fs { writeln!(o, "{:.6e} | {} | {:?}", f.s2, f.t3, &f.w[39..]).unwrap(); }
            }
        }
        "cfjob" => {
            // cf1 cfjob J NJ OUT : Part CF, primes u in (3000, U1] with (prime index) % NJ == J
            let job: usize = a[2].parse().unwrap();
            let nj: usize = a[3].parse().unwrap();
            let t0 = Instant::now();
            let fs = two::families2();
            let us: Vec<u64> = (3001..=two::U1).filter(|&u| two::is_prime(u)).collect();
            let mine: Vec<u64> = us.iter().enumerate().filter(|(i, _)| i % nj == job).map(|(_, &u)| u).collect();
            let mut st = Stat::new();
            let mut sv = Vec::new();
            let (mut np, mut nu) = (0u64, 0u64);
            let mut stopped = false;
            for &u in &mine {
                let (s, v, p, n) = two::part_cf(&fs, u, u + 1);
                st.merge(&s);
                sv.extend(v);
                np += p;
                if n == u64::MAX { stopped = true; break; }
                nu += n;
            }
            let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&a[4]).unwrap();
            for s in &sv { writeln!(o, "{} cfjob={}", s, job).unwrap(); }
            if stopped { writeln!(o, "STOPPED cfjob={}/{}", job, nj).unwrap(); } else {
                writeln!(o, "CFJOB {}/{} u_count={} pairs={} {} t={:.1}s DONE", job, nj, nu, np, st.line(), t0.elapsed().as_secs_f64()).unwrap();
            }
        }
        "ljob" => {
            // cf1 ljob J NJ OUT : Part L, families (S(W) > 2 - 1/U1 - 1/ZB exactly, t_W != 3 mod 4) with index % NJ == J
            let job: usize = a[2].parse().unwrap();
            let nj: usize = a[3].parse().unwrap();
            let t0 = Instant::now();
            let fs = two::families2();
            let zb = BigUint::from(two::ZB);
            let mut st = two::LStat::default();
            let mut sv = Vec::new();
            let mut idx = 0usize;
            let mut stopped = false;
            for f in &fs {
                if f.s2 < -1.0 / two::U1 as f64 - 1e-9 { break; }
                let (d, n) = dn(&f.w);
                // exact: S(W) > 2 - 1/U1 - 1/ZB  <=>  n U1 ZB > d (2 U1 ZB - ZB - U1)
                if &n * two::U1 * &zb <= &d * (BigUint::from(2 * two::U1) * &zb - &zb - two::U1) { continue; }
                if f.t3 == 3 { continue; }
                let my = idx % nj == job;
                idx += 1;
                if !my { continue; }
                if std::path::Path::new("STOP").exists() { stopped = true; break; }
                let s = two::part_l_family(&f.w, &mut sv);
                st.add(&s);
            }
            let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&a[4]).unwrap();
            for s in &sv { writeln!(o, "{} ljob={}", s, job).unwrap(); }
            if stopped { writeln!(o, "STOPPED ljob={}/{}", job, nj).unwrap(); } else {
                writeln!(o, "LJOB {}/{} families_total={} {} t={:.1}s DONE", job, nj, idx, st.line(), t0.elapsed().as_secs_f64()).unwrap();
            }
        }
        "cfprof" => {
            // timing of the pieces of do_family on 20000 pairs (W, u)
            let fs = two::families2();
            let mut rng = Rng(5);
            let mut pairs: Vec<Vec<u64>> = Vec::new();
            while pairs.len() < 20000 {
                let f = &fs[rng.below(50000) as usize];
                let u = 3001 + rng.below(1_000_000);
                if !two::is_prime(u) { continue; }
                let mut w = f.w.clone(); w.push(u); w.sort(); pairs.push(w);
            }
            let t0 = Instant::now();
            let mut acc = 0u64;
            let mut discs = Vec::new();
            for w in &pairs { let (d, f) = dn(w); acc += d.bits(); discs.push((d, f)); }
            let t1 = t0.elapsed().as_secs_f64();
            let mut ss = Vec::new();
            for (d, f) in &discs { let du = &(f - &(d * 2u32)) * &(f + &(d * 2u32)); let s = du.sqrt(); acc += s.bits(); ss.push((du, s)); }
            let t2 = t0.elapsed().as_secs_f64();
            for w in &pairs { acc += ln_bound(&w[1..], 0.42) as u64; }
            let t3 = t0.elapsed().as_secs_f64();
            let mut st = CfStat::default();
            for (i, (du, s)) in ss.iter().enumerate() {
                let (d, f) = &discs[i];
                let disc = BigInt::from(du.clone());
                for root in 0..2 {
                    let fi = BigInt::from(f.clone()); let di = BigInt::from(d.clone()) * BigInt::from(2);
                    let (p0, q0) = if root == 0 { (fi, di) } else { (-fi, -di) };
                    let mut k = 0; cf_expand(&disc, s, p0, q0, true, &mut st, &mut |_a| { k += 1; k < 50 });
                }
            }
            let t4 = t0.elapsed().as_secs_f64();
            println!("CFPROF per pair: dn {:.2}us, disc+sqrt {:.2}us, ln_bound {:.2}us, cf 2x50 steps {:.2}us (acc {})", t1 / 0.02, (t2 - t1) / 0.02, (t3 - t2) / 0.02, (t4 - t3) / 0.02, acc);
        }
        "singlecmp" => {
            // single-expansion mode (r- = 1/r+) against two expansions, on N random pairs (W, u), u <= UMAX, in strong
            // and test-all (weak_all) mode: every counter except the CF step counts and the timing must agree
            let n: usize = a[2].parse().unwrap();
            let umax: u64 = a[3].parse().unwrap();
            let fs = two::families2();
            let mut rng = Rng(77);
            let mut bad = 0u64;
            let mut tt = [0f64; 2];
            for wa in [false, true] {
                let mut sts = [Stat::new(), Stat::new()];
                let mut svs: [Vec<String>; 2] = [vec![], vec![]];
                let mut k = 0;
                while k < n {
                    let f = &fs[rng.below(50000) as usize];
                    let u = 3001 + rng.below(umax - 3000);
                    if !two::is_prime(u) { continue; }
                    k += 1;
                    let mut w = f.w.clone(); w.push(u); w.sort();
                    let (d, fnum) = dn(&w);
                    for sm in 0..2 {
                        let ctx = Ctx { z1: BigUint::from(two::ZB), weak_all: wa, single: sm == 1, exact_ref: false };
                        let t0 = Instant::now();
                        let mut s1 = Stat::new();
                        do_family(&w, &d, &fnum, &ctx, &mut s1, &mut svs[sm]);
                        tt[sm] += t0.elapsed().as_secs_f64();
                        sts[sm].merge(&s1);
                    }
                }
                let key = |s: &Stat| (s.fam, s.special, s.strong, s.weak, s.unres, s.conv, s.flagged, s.stage, s.surv, s.hash);
                let ok = key(&sts[0]) == key(&sts[1]) && svs[0] == svs[1];
                if !ok { bad += 1; }
                println!("SINGLECMP weak_all={} two: {}\nSINGLECMP weak_all={} one: {}\n  agree={}", wa, sts[0].line(), wa, sts[1].line(), ok);
            }
            println!("SINGLECMP time two={:.2}s one={:.2}s mismatches={}", tt[0], tt[1], bad);
        }
        "ucrtcmp" => {
            // ucrt (reference: all residues, then Garner) against ucrt_fast (lazy), on random 11-subsets of the odd primes
            // of random families, and on planted instances (sw shifted so that 1/u = p - sigma(W \ A) mod p^2 for a
            // chosen u <= 2^60, or u slightly above 2^60, or one residue spoiled).
            let fs = two::families2();
            let mut rng = Rng(99);
            let (mut n, mut bad, mut pass, mut ppass, mut pkill) = (0u64, 0u64, 0u64, 0u64, 0u64);
            for it in 0..2000 {
                let f = &fs[rng.below(fs.len() as u64) as usize];
                let mut ct = two::CTab2::new(&f.w);
                for _ in 0..500 {
                    let mut m = 0u64;
                    while m.count_ones() < 11 { m |= 1u64 << rng.below(58); }
                    let r1 = two::ucrt(&ct, m).0 == 2;
                    let r2 = two::ucrt_fast(&ct, m);
                    let r3 = two::ucrt2(&ct, m);
                    n += 1;
                    if r1 != r2 || r1 != r3 { bad += 1; }
                    if r1 { pass += 1; }
                }
                // planted
                let mut m = 0u64;
                while m.count_ones() < 11 { m |= 1u64 << rng.below(58); }
                let kind = it % 3;
                let u: u64 = match kind { 0 => 3001 + rng.below(1u64 << 59), 1 => (1u64 << 60) + 1 + rng.below(1u64 << 40), _ => 3001 + rng.below(1u64 << 50) };
                let mut ok = true;
                let mut y = m;
                let mut spoil = kind == 2;
                while y != 0 {
                    let i = y.trailing_zeros() as usize;
                    y &= y - 1;
                    let (p, mm) = (ct.p[i], ct.m[i]);
                    if u % p == 0 { ok = false; break; }
                    let iu = two::inv_mod(u % mm, mm).unwrap();
                    let mut s = 0u64;
                    let mut z = m & !(1u64 << i);
                    while z != 0 { let j = z.trailing_zeros() as usize; s = (s + ct.inv[i][j]) % mm; z &= z - 1; }
                    // want sw - s = p - iu  (mod mm)
                    let mut v = (p % mm + mm - iu + s) % mm;
                    if spoil && y == 0 { v = (v + 1) % mm; spoil = false; }
                    ct.sw[i] = v;
                }
                if !ok { continue; }
                let r1 = two::ucrt(&ct, m);
                let r2 = two::ucrt_fast(&ct, m);
                let r3 = two::ucrt2(&ct, m);
                let want = kind == 0;
                if (r1.0 == 2) != r2 || r3 != r2 || r2 != want || (kind == 0 && r1.1 != u as u128) { bad += 1; println!("PLANT MISMATCH kind={} u={} r1={:?} r2={}", kind, u, r1, r2); }
                if r2 { ppass += 1; } else { pkill += 1; }
            }
            println!("UCRTCMP random={} pass={} planted_pass={} planted_kill={} mismatches={}", n, pass, ppass, pkill, bad);
        }
        "findcmp" => {
            // fam::find (reference, from split1249) against two::find_fast on the C1 and C2 windows of N families
            let n: usize = a[2].parse().unwrap();
            let fs = two::families2();
            let e: i128 = 1i128 << fam::KB;
            let mut bad = 0;
            let (mut tr, mut tf) = (0f64, 0f64);
            for i in 0..n {
                let f2 = &fs[(i * 104729) % 50000];
                let f = fam::Fam::new(f2.w.clone());
                let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
                for (k, a0, b0, rg) in [(11usize, two::ZB, two::U1, 0u8), (10, two::U1, two::ZB, 1)] {
                    for &(lo, hi) in &fam::window(&f.d, &f.n, a0, b0, rg) {
                        let (ylo, yhi) = (lo - e / 2 - k as i128, hi - e / 2);
                        let (mut c1, mut h1, mut c2, mut h2) = (0u64, 0u64, 0u64, 0u64);
                        let t0 = Instant::now();
                        let w1 = fam::find(&vals, k, ylo, yhi, &mut |m| { c1 += 1; h1 = h1.wrapping_add(mix(m)); });
                        let t1 = Instant::now();
                        let w2 = two::find_fast(&vals, k, ylo, yhi, &mut |m| { c2 += 1; h2 = h2.wrapping_add(mix(m)); });
                        tr += (t1 - t0).as_secs_f64();
                        tf += t1.elapsed().as_secs_f64();
                        if (c1, h1, w1) != (c2, h2, w2) { bad += 1; }
                        println!("FINDCMP fam={} k={} cand={} work={} agree={}", i, k, c1, w1, (c1, h1, w1) == (c2, h2, w2));
                    }
                }
            }
            println!("FINDCMP time ref={:.2}s fast={:.2}s mismatches={}", tr, tf, bad);
        }
        "rdump" => {
            // cf1 rdump N OUT: random (family, A) for GP (xcheck2.gp): W | odd primes of A | resid per p (largest first) |
            // ucrt2 decision | cascade decision (both computed by the production functions)
            let n: usize = a[2].parse().unwrap();
            let fs = two::families2();
            let mut rng = Rng(4242);
            let mut o = std::fs::File::create(&a[3]).unwrap();
            for _ in 0..n {
                let f = &fs[rng.below(fs.len() as u64) as usize];
                let ct = two::CTab2::new(&f.w);
                let k = 10 + rng.below(2) as u32;
                let mut m = 0u64;
                while m.count_ones() < k { m |= 1u64 << rng.below(58); }
                let ap: Vec<u64> = (0..58).filter(|&i| m >> i & 1 == 1).map(|i| f.w[i + 1]).collect();
                let rs: Vec<u64> = (0..58).rev().filter(|&i| m >> i & 1 == 1).map(|i| ct.resid(m, i)).collect();
                let wv: Vec<String> = f.w.iter().map(|x| x.to_string()).collect();
                let av: Vec<String> = ap.iter().map(|x| x.to_string()).collect();
                let rv: Vec<String> = rs.iter().map(|x| x.to_string()).collect();
                writeln!(o, "{};{};{};{};{}", wv.join(","), av.join(","), rv.join(","), two::ucrt2(&ct, m) as u8, ct.cascade(m) as u8).unwrap();
            }
        }
        "lxcheck" => {
            // listing cross-check: fam::run_regime (find + exact window test) against the independent f64 lister
            // two::xcheck_regime, C1 = (ii) with (ZB, B) k = 11 and C2 = (iii) with (B, ZB) k = 10, B = arg
            let n: usize = a[2].parse().unwrap();
            let bb: u64 = a[3].parse().unwrap();
            let fs = two::families2();
            let mut bad = 0;
            for i in 0..n {
                let f2 = &fs[(i * 7919 + 13) % 50000];
                let f = fam::Fam::new(f2.w.clone());
                for (k, a0, b0, rg) in [(11usize, two::ZB, bb, 0u8), (10, bb, two::ZB, 1)] {
                    let mut h = 0u64;
                    let (st, _sv) = fam::run_regime(&f, a0, b0, rg, k, true, &mut |m, _| { h = h.wrapping_add(mix(m)); });
                    let (c, inw, hx) = two::xcheck_regime(&f, a0, b0, rg, k, true);
                    let ok = st.inwin as u64 == inw && st.hash == hx;
                    if !ok { bad += 1; }
                    println!("LXCHECK fam={} regime={} find: cand={} inwin={} h={:016x} | f64: cand={} inwin={} h={:016x} agree={}", i, rg, st.cand, st.inwin, st.hash, c, inw, hx, ok);
                }
            }
            println!("LXCHECK mismatches={}", bad);
        }
        "paircount" => {
            // independent recount of the Part CF pairs: per class t_W, the values S(W) - 2 sorted; for each prime u in
            // (3000, U1] with t_W + [u = 3 mod 4] in {1, 2} mod 4, count S(W) - 2 > -1/u - 1/ZB by binary search (f64);
            // also the smallest distance to the threshold (must be far above f64 error)
            let fs = two::families2();
            let mut cl: Vec<Vec<f64>> = vec![vec![]; 4];
            for f in &fs { cl[f.t3].push(f.s2); }
            for c in cl.iter_mut() { c.sort_by(|x, y| x.partial_cmp(y).unwrap()); }
            let (mut tot, mut nu, mut mind) = (0u64, 0u64, 1e9f64);
            let mut u = 3001u64;
            while u <= two::U1 {
                if two::is_prime(u) {
                    nu += 1;
                    let thr = -1.0 / (u as f64) - 1e-19;
                    for t in 0..4 {
                        let s = (t + (u % 4 == 3) as usize) % 4;
                        if s == 0 || s == 3 { continue; }
                        let c = &cl[t];
                        let j = c.partition_point(|&x| x <= thr);
                        tot += (c.len() - j) as u64;
                        if j < c.len() { mind = mind.min(c[j] - thr); }
                        if j > 0 { mind = mind.min(thr - c[j - 1]); }
                    }
                }
                u += 2;
            }
            println!("PAIRCOUNT u_count={} pairs={} min_dist={:.3e}", nu, tot, mind);
        }
        "lbench" => {
            let fs = two::families2();
            let n: usize = a[2].parse().unwrap();
            let cand: Vec<&two::Fam2> = fs.iter().filter(|f| f.s2 > -1.0 / two::U1 as f64 && f.t3 != 3).collect();
            for i in 0..n {
                let f = cand[(i * 7919) % cand.len()];
                let t0 = Instant::now();
                let mut sv = Vec::new();
                let s = two::part_l_family(&f.w, &mut sv);
                println!("LBENCH s2={:.3e} {} t={:.2}s", f.s2, s.line(), t0.elapsed().as_secs_f64());
            }
        }
        "listbench" => {
            let small = primes_upto(167);
            let fams: Vec<Vec<u64>> = std::fs::read_to_string(&a[2]).unwrap().lines().map(|l| {
                let mut w = small.clone();
                w.extend(l.trim().trim_start_matches('[').trim_end_matches(']').split(',').map(|x| x.trim().parse::<u64>().unwrap()));
                w
            }).collect();
            let _ = fams;
        }
        "twotail" => {
            // cf1 twotail FAMFILE NFAM UMAX : two-large-primes experiment.  W' = W u {u} (W a 59-family of FAMFILE, u a
            // random prime in (3000, UMAX]); the convergent identity holds for U = W' u {z} whatever side u is on.
            // Runs the one-tail engine on W' with z >= Z0 = 19,594,951 in the a-priori bound; prints premise pass
            // rates and the cost per (W, u).
            let small = primes_upto(167);
            let fams: Vec<Vec<u64>> = std::fs::read_to_string(&a[2]).unwrap().lines().map(|l| {
                let mut w = small.clone();
                w.extend(l.trim().trim_start_matches('[').trim_end_matches(']').split(',').map(|x| x.trim().parse::<u64>().unwrap()));
                w
            }).collect();
            let nf: usize = a[3].parse().unwrap();
            let umax: u64 = a[4].parse().unwrap();
            let ctx = Ctx { z1: BigUint::from(19594951u64), weak_all: false, single: false, exact_ref: false };
            let mut rng = Rng(307);
            let mut st = Stat::new();
            let mut sv = Vec::new();
            let t0 = Instant::now();
            for i in 0..nf {
                let w0 = &fams[(i * 7919) % fams.len()];
                let u = loop {
                    let c = 3001 + rng.below(umax - 3000);
                    if c % 2 == 1 && (3..).step_by(2).take_while(|d| d * d <= c).all(|d| c % d != 0) { break c; }
                };
                let mut w = w0.clone();
                w.push(u);
                w.sort();
                let (d, f) = dn(&w);
                do_family(&w, &d, &f, &ctx, &mut st, &mut sv);
            }
            let dt = t0.elapsed().as_secs_f64();
            println!("TWOTAIL umax={} pairs={} {} t={:.2}s per_pair={:.2}us", umax, nf, st.line(), dt, dt * 1e6 / nf as f64);
            for s in sv.iter().take(3) { println!("  {}", s); }
        }
        "dumpsample" => {
            // print sampled families (for the GP cross-check)
            let z1 = read_z1();
            let en = mk_enum(&z1);
            let every: u64 = a[2].parse().unwrap();
            let fams = sample_families(&en, &z1, every, a[3].parse().unwrap());
            let ctx = Ctx { z1: z1.clone(), weak_all: true, single: false, exact_ref: false };
            for w in &fams {
                let (d, f) = dn(w);
                let mut st = Stat::new();
                let mut sv = Vec::new();
                do_family(w, &d, &f, &ctx, &mut st, &mut sv);
                // M_W is recomputed here only to print it: rerun the bound
                let s2 = big_ratio(&(&f - &d * 2u32), &d);
                let delta0 = (s2 * (4.0 + s2)).sqrt();
                let lp = (2.0 + s2 - delta0) / 2.0 - 0.5 - (2.0 + s2) / (z1.to_f64().unwrap() * delta0) - 1e-9;
                let lnm = ln_bound(&w[1..], lp) + 1e-6;
                let m: u128 = (lnm.exp() * (1.0 + 1e-12)).ceil() as u128 + 1;
                println!("{:?} | {} | conv={} stages={:?}", &w[39..], m, st.conv, st.stage);
            }
        }
        _ => {
            eprintln!("modes: gate59 FILE | count | tree | job J NJ MOD4 OUT | selftest [EVERY] | weakcmp EVERY | dumpsample EVERY N");
        }
    }
}
