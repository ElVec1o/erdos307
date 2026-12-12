// sides (2026-12-12): no side with exactly k primes, 5 <= k <= 10, in a solution with |U| = 61.
//
// Setting.  sigma(P) sigma(Q) = 1, |P| = k, |Q| = 61 - k, U = P u Q.  Used facts (see the note
// private/ROOM/sides_2026_12_12/note.md, section 2, for the proofs):
//  (F1) parity: 2 in P iff k is odd.
//  (F2) every prime <= 167 lies in U (cor:l61n167).
//  (F3) S(U) > 2 (lem:l61nec (M)); hence at most two primes of U exceed 3000 (T_58 + 3/3001 < 2).
//  (F4) z = max P > ZL(k) (k z^{k-1} > N(P) = D(Q) >= product of the 61-k smallest admissible primes; checked here).
//  (F5) mass window: g(t) = t + 1/t; g(sigma(P)) = S(U) = T167 + sigma(Y) + (tails), Y = U n (167,3000],
//       |Y| = 21 (one prime above 3000) or 20 (two).  sigma(Y) <= sigma(T) - (f smallest of T) + sigma(F), T the
//       first |Y| primes after 167, F = the primes of P n (167,3000] outside T, f = |F|.
//  (F6) local condition: for q in Q, sigma(P) = q (mod q^2).
// Cases (u = the second prime of U above 3000, if any):
//  Part I   (u absent, or u in Q with u <= 2^30): A = P \ {z}, |A| = k-1.  For q in Q0 = {q <= 167} \ A,
//           1/z = q - sigma(A) mod q^2, so z = z0 (mod M), M = D(Q0)^2.  If z < M then z = z0 and z0 <= zmax2(A)
//           with zmax2(A)/M(A) < 2^-30 for every A (note, section 2); if z >= M then u > 2^60 (Part II).
//           Kernel: frac(z0/M) in u128 fixed point (error < 2^-107); kill iff frac > 2^-30.  Survivors: exact test.
//  Part II  (u in Q, u > 2^30): W = U \ {u,z} has S(W) > 2 - 2^-30 - 1/ZL (a family), A = P \ {z} subset of W,
//           x = sigma(A): x(S-x) < 1 <= (x + 1/ZL)(S - x + 2^-30).  Exact test: prop:l61cf(b).
//  Part III (u in P): W = U \ {u,z}, S(W) > 2 - 1/3001 - 1/ZL, A' = P \ {u,z} subset of W, x = sigma(A'):
//           x(S-x) < 1 <= (x + 1/3001 + 1/ZL)(S - x).  Exact test: f | N(Q), uz, u+z, discriminant.
// All decisions are exact integer computations (fixed point with outward rounding, or BigInt); f64 is used only to
// choose scan ranges that are then padded by 1e-6 (see scan()), and never to discard a candidate.
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::HashMap;
use std::io::Write;
use std::time::Instant;
mod k9;
mod k9test;

const E: u128 = 1u128 << 60; // fixed point for the A-lists and the windows
const KB: u32 = 100; // fixed point 2^-100 for the family enumeration
static TOPJ: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();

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
fn rl(p: u64) -> u128 {
    E / p as u128
}
fn ru(p: u64) -> u128 {
    (E + p as u128 - 1) / p as u128
}
fn dn(v: &[u64]) -> (BigInt, BigInt) {
    let mut d = BigInt::one();
    let mut n = BigInt::zero();
    for &p in v {
        n = n * p + &d;
        d = d * p;
    }
    (d, n)
}
fn modinv(a: i64, m: i64) -> Option<i64> {
    let (mut r0, mut r1) = (a.rem_euclid(m), m);
    let (mut s0, mut s1) = (1i64, 0i64);
    while r1 != 0 {
        let q = r0 / r1;
        let t = r0 - q * r1;
        r0 = r1;
        r1 = t;
        let t = s0 - q * s1;
        s0 = s1;
        s1 = t;
    }
    if r0 != 1 {
        None
    } else {
        Some(s0.rem_euclid(m))
    }
}
fn powmod_big(b: &BigInt, e: &BigInt, m: &BigInt) -> BigInt {
    b.modpow(e, m)
}
// certified compositeness (Fermat witness) or "probably prime"
fn composite_witness(n: &BigInt) -> Option<u64> {
    if n <= &BigInt::from(3) {
        return None;
    }
    if n.is_even() {
        return Some(2);
    }
    for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let ab = BigInt::from(a);
        if &ab >= n {
            break;
        }
        if powmod_big(&ab, &(n - 1u32), n) != BigInt::one() {
            return Some(a);
        }
    }
    None
}

// ZL(k): a power of 10 with k ZL^{k-1} <= product of the 61-k smallest admissible primes (asserted)
fn zl(k: usize) -> u128 {
    let e = match k {
        5 => 26,
        6 => 20,
        7 => 17,
        8 => 13,
        9 => 12,
        10 => 10,
        _ => panic!("k"),
    };
    let z = 10u128.pow(e);
    let pr = primes_upto(400);
    let adm: Vec<u64> = pr.iter().cloned().filter(|&p| !(k % 2 == 1 && p == 2)).collect();
    let dmin: BigInt = adm[..61 - k].iter().fold(BigInt::one(), |a, &p| a * p);
    let lhs = BigInt::from(k) * BigInt::from(z).pow((k - 1) as u32);
    assert!(lhs <= dmin, "ZL check failed");
    z
}

struct Ctx {
    k: usize,
    zl: u128,
    pool: Vec<u64>, // odd primes <= 3000
    plo: Vec<u128>,
    pup: Vec<u128>,
    psu: Vec<u128>, // prefix sums of pup
    nsmall: usize,  // number of odd primes <= 167 (38)
    lo: u128,
    hi: u128,
    t167u: u128,
    t21: Vec<u64>,
    t20: Vec<u64>,
    st21u: u128,
    st20u: u128,
    sm21: Vec<u128>, // sm21[f] = sum of the f smallest reciprocals of T21, rounded down
    sm20: Vec<u128>,
    ex_one: u128,
    ex_uq: u128,
    ex_l2: u128,
}

fn ctx(k: usize) -> Ctx {
    let zlv = zl(k);
    let pr = primes_upto(3000);
    let pool: Vec<u64> = pr.iter().cloned().filter(|&p| p != 2).collect();
    let plo: Vec<u128> = pool.iter().map(|&p| rl(p)).collect();
    let pup: Vec<u128> = pool.iter().map(|&p| ru(p)).collect();
    let mut psu = vec![0u128; pool.len() + 1];
    for i in 0..pool.len() {
        psu[i + 1] = psu[i] + pup[i];
    }
    let nsmall = pool.iter().filter(|&&p| p <= 167).count();
    let t167u: u128 = pr.iter().filter(|&&p| p <= 167).map(|&p| ru(p)).sum();
    let after: Vec<u64> = pr.iter().cloned().filter(|&p| p > 167).collect();
    let t21 = after[..21].to_vec();
    let t20 = after[..20].to_vec();
    let st21u = t21.iter().map(|&p| ru(p)).sum();
    let st20u = t20.iter().map(|&p| ru(p)).sum();
    let mut sm21 = vec![0u128];
    for i in 0..21 {
        let v = sm21[i] + rl(t21[20 - i]);
        sm21.push(v);
    }
    let mut sm20 = vec![0u128];
    for i in 0..20 {
        let v = sm20[i] + rl(t20[19 - i]);
        sm20.push(v);
    }
    let ezl = (E + zlv - 1) / zlv; // ceil(E/ZL)
    let e3001 = ru(3001);
    Ctx {
        k,
        zl: zlv,
        pool,
        plo,
        pup,
        psu,
        nsmall,
        lo: E * 92 / 100,
        hi: E * 109 / 100,
        t167u,
        t21,
        t20,
        st21u,
        st20u,
        sm21,
        sm20,
        ex_one: 2 * ezl + 2,
        ex_uq: e3001 + 2 * ezl + 2,
        ex_l2: (6 * E + 5 * 3001 - 1) / (5 * 3001) + 2 * ezl + 2,
    }
}

// keep iff exists x in [xl,xh] with x^2 + 1 <= C x (C given as an upper bound cu, all scaled by E)
fn keep(xl: u128, xh: u128, cu: u128) -> bool {
    xl * xl + E * E <= cu * xh
}

#[derive(Clone, Copy, Default)]
struct Leaf {
    one: bool,
    uq: bool,
    l2: bool,
}
fn classify(c: &Ctx, a: &[u64], xl: u128, xh: u128, list2: bool) -> Leaf {
    // far primes w.r.t. T21 (> 281) and T20 (> 277)
    let (mut f21, mut s21, mut f20, mut s20) = (0usize, 0u128, 0usize, 0u128);
    for &p in a {
        if p > 167 && p > *c.t21.last().unwrap() {
            f21 += 1;
            s21 += ru(p);
        }
        if p > 167 && p > *c.t20.last().unwrap() {
            f20 += 1;
            s20 += ru(p);
        }
    }
    let mut lf = Leaf::default();
    if !list2 {
        if f21 <= 21 {
            lf.one = keep(xl, xh, c.t167u + c.st21u - c.sm21[f21] + s21 + c.ex_one);
        }
        if f20 <= 20 {
            lf.uq = keep(xl, xh, c.t167u + c.st20u - c.sm20[f20] + s20 + c.ex_uq);
        }
    } else if f20 <= 20 {
        lf.l2 = keep(xl, xh, c.t167u + c.st20u - c.sm20[f20] + s20 + c.ex_l2);
    }
    lf
}

// DFS over m odd primes (and 2 if k odd); calls leaf(a, xl, xh)
fn enum_sets<F: FnMut(&[u64], u128, u128)>(c: &Ctx, m: usize, leaf: &mut F) {
    let mut cur: Vec<u64> = Vec::new();
    let (b, bl) = if c.k % 2 == 1 { (E / 2, true) } else { (0, false) };
    if bl {
        cur.push(2);
    }
    fn rec<F: FnMut(&[u64], u128, u128)>(c: &Ctx, i: usize, left: usize, xl: u128, xh: u128, cur: &mut Vec<u64>, leaf: &mut F) {
        if left == 0 {
            if xh >= c.lo && xl <= c.hi {
                leaf(cur, xl, xh);
            }
            return;
        }
        let n = c.pool.len();
        let mut j = i;
        while j + left <= n {
            if let Some(tj) = *TOPJ.get_or_init(|| std::env::var("TOPJ").ok().map(|s| s.parse().unwrap())) { if cur.len() == (c.k % 2) && j != tj { j += 1; continue; } }
            if xh + c.psu[j + left] - c.psu[j] < c.lo {
                break;
            }
            let nl = xl + c.plo[j];
            if nl > c.hi {
                j += 1;
                continue;
            }
            cur.push(c.pool[j]);
            rec(c, j + 1, left - 1, nl, xh + c.pup[j], cur, leaf);
            cur.pop();
            j += 1;
        }
    }
    rec(c, 0, m, b, b, &mut cur, leaf);
}

// ---------------------------------------------------------------------------------------------------------------
// Part I kernel
struct Crt {
    qs: Vec<u64>,          // the 39 primes <= 167
    invp: Vec<Vec<u32>>,   // invp[qi][p] for p in 2..=3000 (p != q): p^{-1} mod q^2 (index by p)
    invtab: Vec<Vec<u32>>, // invtab[qi][w] = w^{-1} mod q^2 or 0
    invsq: Vec<Vec<u64>>,  // invsq[qi][qj] = (qj^2)^{-1} mod qi^2
}
fn crt_tables() -> Crt {
    let qs = primes_upto(167);
    let mut invp = Vec::new();
    let mut invtab = Vec::new();
    let mut invsq = Vec::new();
    for &q in &qs {
        let m = (q * q) as i64;
        let mut row = vec![0u32; 3001];
        for p in 2..=3000i64 {
            if p as u64 % q != 0 {
                row[p as usize] = modinv(p, m).unwrap() as u32;
            }
        }
        invp.push(row);
        let mut t = vec![0u32; m as usize];
        for w in 1..m {
            if w as u64 % q != 0 {
                t[w as usize] = modinv(w, m).unwrap() as u32;
            }
        }
        invtab.push(t);
        invsq.push(qs.iter().map(|&q2| if q2 == q { 0 } else { modinv((q2 * q2) as i64, m).unwrap() as u64 }).collect());
    }
    Crt { qs, invp, invtab, invsq }
}
// floor(a 2^128 / b), a < b
fn fx128(a: u128, b: u128) -> u128 {
    let mut qd = u128::MAX / b;
    let mut rem = u128::MAX % b + 1;
    if rem == b {
        qd += 1;
        rem = 0;
    }
    a * qd + (a * rem) / b
}
// F table for a given A_in mask (bit i = qs[i] in A)
fn ftable(t: &Crt, mask: u64) -> Vec<u128> {
    let n = t.qs.len();
    let mut f = vec![0u128; n];
    for i in 0..n {
        if mask >> i & 1 == 1 {
            continue;
        }
        let q2 = t.qs[i] * t.qs[i];
        let mut inv: u64 = 1;
        for j in 0..n {
            if j != i && mask >> j & 1 == 0 {
                inv = inv * t.invsq[i][j] % q2;
            }
        }
        f[i] = fx128(inv as u128, q2 as u128);
    }
    f
}
// fixed-point frac(z0/M) for the set a, with target residues tgt (tgt[i] = q_i in the real run)
// returns None if some w = 0 mod q (no z), else Some(frac * 2^128 - err), 0 <= err < 2^21
fn frac(t: &Crt, a: &[u64], mask: u64, f: &[u128], tgt: &[u64]) -> Option<u128> {
    let mut s: u128 = 0;
    for i in 0..t.qs.len() {
        if mask >> i & 1 == 1 {
            continue;
        }
        let q = t.qs[i];
        let q2 = q * q;
        let mut x: u64 = 0;
        for &p in a {
            x += t.invp[i][p as usize] as u64;
        }
        let w = ((tgt[i] % q2) + q2 * 16 - x % q2) % q2;
        if w % q == 0 {
            return None;
        }
        let r = t.invtab[i][w as usize] as u128;
        s = s.wrapping_add(r.wrapping_mul(f[i]));
    }
    Some(s)
}
fn mask_of(t: &Crt, a: &[u64]) -> u64 {
    let mut m = 0u64;
    for (i, &q) in t.qs.iter().enumerate() {
        if a.contains(&q) {
            m |= 1 << i;
        }
    }
    m
}
const THR: u128 = 1u128 << 98; // 2^-30
const ERRW: u128 = 1u128 << 21;
fn frac_survives(s: u128) -> bool {
    s <= THR || s >= u128::MAX - ERRW
}

// exact CRT z0 for the set a and targets tgt
fn z0_exact(t: &Crt, a: &[u64], tgt: &[u64]) -> Option<(BigInt, BigInt)> {
    let mut z = BigInt::zero();
    let mut m = BigInt::one();
    let (d, n) = dn(a);
    for (i, &q) in t.qs.iter().enumerate() {
        if a.contains(&q) {
            continue;
        }
        let q2 = BigInt::from(q * q);
        let dm = (&d % &q2).to_i64().unwrap();
        let nm = (&n % &q2).to_i64().unwrap();
        // x = n/d mod q^2 ; w = tgt - x ; r = w^{-1}
        let x = (nm * modinv(dm, (q * q) as i64)?).rem_euclid((q * q) as i64);
        let w = ((tgt[i] as i64) - x).rem_euclid((q * q) as i64);
        let r = modinv(w, (q * q) as i64)?;
        // combine z = z mod m with r mod q2
        let mi = modinv((&m % &q2).to_i64().unwrap(), (q * q) as i64).unwrap();
        let tt = ((r - (&z % &q2).to_i64().unwrap()).rem_euclid((q * q) as i64) * mi).rem_euclid((q * q) as i64);
        z = &z + &m * tt;
        m = &m * &q2;
    }
    Some((z, m))
}

// exact test of z = z0 (Part I): returns a kill reason or "SURVIVOR ..."
fn part1_exact(c: &Ctx, t: &Crt, a: &[u64]) -> String {
    let tgt: Vec<u64> = t.qs.clone();
    let (z0, _m) = match z0_exact(t, a, &tgt) {
        None => return "kill:noinv".into(),
        Some(v) => v,
    };
    if z0 <= BigInt::from(c.zl) {
        return "kill:z0<=ZL".into();
    }
    if let Some(w) = composite_witness(&z0) {
        return format!("kill:z0 composite (witness {})", w);
    }
    let (d, n) = dn(a);
    let mut rest = &d + &z0 * &n; // = D(Q) if z = z0
    let mut q: Vec<u64> = Vec::new();
    for p in primes_upto(3000) {
        let pb = BigInt::from(p);
        if (&rest % &pb).is_zero() {
            if a.contains(&p) {
                return format!("kill:{} divides D(Q) and lies in A", p);
            }
            rest = &rest / &pb;
            if (&rest % &pb).is_zero() {
                return format!("kill:{}^2 divides D(Q)", p);
            }
            q.push(p);
        }
    }
    for &qq in &t.qs {
        if !a.contains(&qq) && !q.contains(&qq) {
            return format!("kill:{} not in Q", qq);
        }
    }
    let ntot = a.len() + 1 + q.len() + if rest > BigInt::one() { 1 } else { 0 };
    if ntot != 61 {
        return format!("kill:|U| = {}", ntot);
    }
    if rest > BigInt::one() {
        if let Some(w) = composite_witness(&rest) {
            return format!("kill:cofactor composite (witness {})", w);
        }
    }
    let mut qset: Vec<BigInt> = q.iter().map(|&p| BigInt::from(p)).collect();
    if rest > BigInt::one() {
        qset.push(rest.clone());
    }
    let dq: BigInt = qset.iter().fold(BigInt::one(), |x, y| x * y);
    let nq: BigInt = qset.iter().map(|y| &dq / y).fold(BigInt::zero(), |x, y| x + y);
    if nq != &d * &z0 {
        return "kill:N(Q) != D(P)".into();
    }
    format!("SURVIVOR partI A={:?} z={} u={}", a, z0, rest)
}

fn part1(k: usize, nsh: usize, sh: usize, out: &str) {
    let c = ctx(k);
    let t = crt_tables();
    let tgt: Vec<u64> = t.qs.clone();
    let mut o = std::fs::OpenOptions::new().create(true).append(true).open(out).unwrap();
    let t0 = Instant::now();
    let (mut leaves, mut inlist, mut noinv, mut surv, mut nshard) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut last_mask = u64::MAX;
    let mut f: Vec<u128> = Vec::new();
    let mut lines: Vec<String> = Vec::new();
    // DUMP=path: write every A of the shard (for the independent GP check, small k only)
    let mut dump = std::env::var("DUMP").ok().map(|p| std::io::BufWriter::new(std::fs::File::create(p).unwrap()));
    let m = k - 1 - (k % 2);
    writeln!(o, "START part1 k={} shard={}/{} ZL={}", k, sh, nsh, c.zl).unwrap();
    enum_sets(&c, m, &mut |a: &[u64], xl, xh| {
        leaves += 1;
        let lf = classify(&c, a, xl, xh, false);
        if !(lf.one || lf.uq) {
            return;
        }
        inlist += 1;
        let mask = mask_of(&t, a);
        // shard on the A_in mask
        if (mask.wrapping_mul(0x9E3779B97F4A7C15) >> 32) as usize % nsh != sh {
            return;
        }
        nshard += 1;
        if let Some(d) = dump.as_mut() {
            writeln!(d, "{}", a.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",")).unwrap();
        }
        if mask != last_mask {
            f = ftable(&t, mask);
            last_mask = mask;
        }
        match frac(&t, a, mask, &f, &tgt) {
            None => noinv += 1,
            Some(s) => {
                if frac_survives(s) {
                    surv += 1;
                    lines.push(format!("FRACSURV A={:?} -> {}", a, part1_exact(&c, &t, a)));
                }
            }
        }
    });
    for l in &lines {
        writeln!(o, "{}", l).unwrap();
    }
    let nsurv_exact = lines.iter().filter(|l| l.contains("SURVIVOR")).count();
    writeln!(
        o,
        "DONE part1 k={} shard={}/{} leaves={} in_list={} in_shard={} noinv={} frac_surv={} survivors={} t={:.1}s",
        k, sh, nsh, leaves, inlist, nshard, noinv, surv, nsurv_exact, t0.elapsed().as_secs_f64()
    )
    .unwrap();
}

// ---------------------------------------------------------------------------------------------------------------
// families: 59-sets W, all primes <= 167 included, other 20 primes in (167,3000], S(W) > 2 - eps, eps = 1/ea + 1/eb
fn families(ea: u128, eb: u128) -> Vec<Vec<u64>> {
    let pr = primes_upto(3000);
    let small: Vec<u64> = pr.iter().cloned().filter(|&p| p <= 167).collect();
    let big: Vec<u64> = pr.iter().cloned().filter(|&p| p > 167).collect();
    let e: u128 = 1u128 << KB;
    let up: Vec<u128> = big.iter().map(|&p| (e + p as u128 - 1) / p as u128).collect();
    let mut ps = vec![0u128; big.len() + 1];
    for i in 0..big.len() {
        ps[i + 1] = ps[i] + up[i];
    }
    let s0: u128 = small.iter().map(|&p| (e + p as u128 - 1) / p as u128).sum();
    let td = BigInt::from(ea) * BigInt::from(eb);
    let tn = &td * 2 - BigInt::from(ea) - BigInt::from(eb);
    let tlo: u128 = Integer::div_floor(&(&tn * BigInt::from(e)), &td).to_u128().unwrap();
    let mut out = Vec::new();
    let mut cur: Vec<u64> = small.clone();
    #[allow(clippy::too_many_arguments)]
    fn rec(big: &[u64], up: &[u128], ps: &[u128], i: usize, left: usize, s: u128, tlo: u128, tn: &BigInt, td: &BigInt, cur: &mut Vec<u64>, out: &mut Vec<Vec<u64>>) {
        if left == 0 {
            let (d, n) = dn(cur);
            if &n * td > &d * tn {
                out.push(cur.clone());
            }
            return;
        }
        let mut j = i;
        while j + left <= big.len() {
            if s + ps[j + left] - ps[j] <= tlo {
                break;
            }
            cur.push(big[j]);
            rec(big, up, ps, j + 1, left - 1, s + up[j], tlo, tn, td, cur, out);
            cur.pop();
            j += 1;
        }
    }
    rec(&big, &up, &ps, 0, 20, s0, tlo, &tn, &td, &mut cur, &mut out);
    out
}

// list entries: (xl, xh, set)
type Entry = (u128, u128, Vec<u64>);
fn build_list(c: &Ctx, list2: bool) -> Vec<Entry> {
    let m = if list2 { c.k - 2 } else { c.k - 1 } - (c.k % 2);
    let mut v: Vec<Entry> = Vec::new();
    enum_sets(c, m, &mut |a: &[u64], xl, xh| {
        let lf = classify(c, a, xl, xh, list2);
        if (list2 && lf.l2) || (!list2 && lf.uq) {
            v.push((xl, xh, a.to_vec()));
        }
    });
    v.sort();
    v
}

// candidate indices of the sorted list whose x may satisfy  1 - eta <= x(S-x) < 1  (S = sf, f64 used for the range
// only, padded by 1e-6; the exact interval tests are applied by the caller to every index returned)
fn scan(list: &[Entry], sf: f64, eta: f64) -> Vec<usize> {
    let pad = 1e-6;
    let a_out = sf * sf / 4.0 - 1.0 + eta;
    if a_out < -1e-9 {
        return vec![];
    }
    let r = a_out.max(0.0).sqrt() + pad;
    let ain = sf * sf / 4.0 - 1.0;
    let rin = if ain > 0.0 { (ain.sqrt() - pad).max(0.0) } else { 0.0 };
    let mut res = Vec::new();
    for (lo, hi) in [(sf / 2.0 - r, sf / 2.0 - rin), (sf / 2.0 + rin, sf / 2.0 + r)] {
        let lo_u = if lo <= 0.0 { 0u128 } else { (lo * E as f64) as u128 };
        let hi_u = (hi * E as f64) as u128 + 1;
        let lo_s = lo_u.saturating_sub(64);
        let st = list.partition_point(|e| e.0 < lo_s);
        let en = list.partition_point(|e| e.0 <= hi_u + 64);
        for i in st..en {
            if res.last().map_or(true, |&l| l < i) {
                res.push(i);
            }
        }
    }
    res
}

fn int_ii(g: &BigInt, gp: &BigInt, h: &BigInt, hp: &BigInt) -> Option<(BigInt, BigInt)> {
    // P-side G = A (with z), Q-side H = W \ A (with u):  g'z + g = h u,  h'u + h = g z.  Returns (u, z).
    let dd = g * h - gp * hp;
    if !dd.is_positive() {
        return None;
    }
    let un = g * g + gp * h;
    if !(&un % &dd).is_zero() {
        return None;
    }
    let zn = h * h + g * hp;
    if !(&zn % &dd).is_zero() {
        return None;
    }
    Some((&un / &dd, &zn / &dd))
}
fn int_iii(f: &BigInt, fp: &BigInt, k: &BigInt, kp: &BigInt) -> Option<(BigInt, BigInt)> {
    let (m, r3) = kp.div_rem(f);
    if !r3.is_zero() || !m.is_positive() {
        return None;
    }
    let num = k - fp * &m;
    if !num.is_positive() || !(&num % f).is_zero() {
        return None;
    }
    let s = &num / f;
    let disc: BigInt = &s * &s - &m * BigInt::from(4);
    if disc.is_negative() {
        return None;
    }
    let r = disc.sqrt();
    if &r * &r != disc || !((&s + &r) % BigInt::from(2)).is_zero() {
        return None;
    }
    Some(((&s - &r) / 2, (&s + &r) / 2))
}

// Parts II and III over a family list; returns (families, window candidates, subset candidates, survivors)
fn part23(c: &Ctx, fams: &[Vec<u64>], list: &[Entry], three: bool, o: &mut std::fs::File, full_scan: bool) -> (u64, u64, u64, u64) {
    let (mut nc, mut ns, mut nsv) = (0u64, 0u64, 0u64);
    let e1 = (E + c.zl - 1) / c.zl; // ceil(E/ZL)
    let e2: u128 = E >> 30; // 2^-30 exactly
    let s3 = ru(3001) + e1; // > 1/3001 + 1/ZL
    let eta = if three { 1.2 * (1.0 / 3001.0 + 1.0 / c.zl as f64) } else { 1.2 * (1.0 / c.zl as f64 + 1.0 / (1u64 << 30) as f64) } + 1e-12;
    for w in fams {
        let (dw, nw) = dn(w);
        let sl: u128 = (&nw * BigInt::from(E)).div_floor(&dw).to_u128().unwrap();
        let su = sl + 1;
        let sf = nw.to_f64().unwrap() / dw.to_f64().unwrap();
        let idx: Vec<usize> = if full_scan { (0..list.len()).collect() } else { scan(list, sf, eta) };
        for i in idx {
            let (xl, xh, ref a) = list[i];
            // exact interval tests: drop if x(S-x) >= 1 surely, or if the upper bound of the right side < 1
            if sl > xh && xl * (sl - xh) >= E * E {
                continue;
            }
            let ok = if three { (xh + s3) * (su.saturating_sub(xl)) >= E * E } else { (xh + e1) * (su.saturating_sub(xl) + e2) >= E * E };
            if !ok {
                continue;
            }
            nc += 1;
            if !a.iter().all(|p| w.binary_search(p).is_ok()) {
                continue;
            }
            ns += 1;
            let b: Vec<u64> = w.iter().cloned().filter(|p| !a.contains(p)).collect();
            let (da, na) = dn(a);
            let (db, nb) = dn(&b);
            let r = if three { int_iii(&da, &na, &db, &nb) } else { int_ii(&da, &na, &db, &nb) };
            if let Some((u, z)) = r {
                nsv += 1;
                writeln!(o, "SURVIVOR part{} W={:?} A={:?} u={} z={}", if three { "III" } else { "II" }, w, a, u, z).unwrap();
            }
        }
    }
    (fams.len() as u64, nc, ns, nsv)
}

fn load_or_build_families(path: &str, ea: u128, eb: u128) -> Vec<Vec<u64>> {
    if let Ok(s) = std::fs::read_to_string(path) {
        let mut v = Vec::new();
        for l in s.lines() {
            if l.starts_with('#') {
                continue;
            }
            v.push(l.split(',').map(|x| x.trim().parse().unwrap()).collect());
        }
        return v;
    }
    let f = families(ea, eb);
    let mut o = std::fs::File::create(path).unwrap();
    writeln!(o, "# 59-sets W, primes<=167 all in, S(W) > 2 - 1/{} - 1/{} (exact)", ea, eb).unwrap();
    for w in &f {
        writeln!(o, "{}", w.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",")).unwrap();
    }
    f
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("lists") => {
            let ks: Vec<usize> = a[2..].iter().map(|s| s.parse().unwrap()).collect();
            for k in ks {
                let c = ctx(k);
                for list2 in [false, true] {
                    let m = if list2 { k - 2 } else { k - 1 } - (k % 2);
                    let (mut n, mut no, mut nu, mut n2) = (0u64, 0u64, 0u64, 0u64);
                    let t0 = Instant::now();
                    enum_sets(&c, m, &mut |s: &[u64], xl, xh| {
                        n += 1;
                        let lf = classify(&c, s, xl, xh, list2);
                        no += lf.one as u64;
                        nu += lf.uq as u64;
                        n2 += lf.l2 as u64;
                    });
                    println!("k={} {} leaves={} onetail={} uQ={} L2={} t={:.1}s", k, if list2 { "L2" } else { "L1" }, n, no, nu, n2, t0.elapsed().as_secs_f64());
                }
            }
        }
        Some("part1") => {
            let k: usize = a[2].parse().unwrap();
            part1(k, a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5]);
        }
        Some("part23") => {
            // part23 k FAM2 FAM3 OUT
            let k: usize = a[2].parse().unwrap();
            let c = ctx(k);
            let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&a[5]).unwrap();
            let t0 = Instant::now();
            let fam2 = load_or_build_families(&a[3], 1u128 << 30, c.zl);
            let fam3 = load_or_build_families(&a[4], 3001, c.zl);
            writeln!(o, "START part23 k={} fam2={} fam3={} t={:.1}s", k, fam2.len(), fam3.len(), t0.elapsed().as_secs_f64()).unwrap();
            let l1 = build_list(&c, false);
            let l2 = build_list(&c, true);
            writeln!(o, "lists k={} L1uQ={} L2={} t={:.1}s", k, l1.len(), l2.len(), t0.elapsed().as_secs_f64()).unwrap();
            let r2 = part23(&c, &fam2, &l1, false, &mut o, false);
            writeln!(o, "partII k={} families={} window={} subset={} survivors={} t={:.1}s", k, r2.0, r2.1, r2.2, r2.3, t0.elapsed().as_secs_f64()).unwrap();
            let r3 = part23(&c, &fam3, &l2, true, &mut o, false);
            writeln!(o, "partIII k={} families={} window={} subset={} survivors={} t={:.1}s", k, r3.0, r3.1, r3.2, r3.3, t0.elapsed().as_secs_f64()).unwrap();
            writeln!(o, "DONE part23 k={} survivors={} t={:.1}s", k, r2.3 + r3.3, t0.elapsed().as_secs_f64()).unwrap();
        }
        Some("selftest") => selftest(a[2].parse().unwrap()),
        Some("k9") => match a[2].as_str() {
            "prep" => {
                let c = ctx(9);
                let f2 = load_or_build_families("prod/fam2_k9.txt", 1u128 << 30, c.zl);
                let f3 = load_or_build_families("prod/fam3_k9.txt", 3001, c.zl);
                println!("k9 prep fam2={} fam3={}", f2.len(), f3.len());
            }
            "work" => k9::work(&a[3], a[4].parse().unwrap(), a[5].parse().unwrap(), &a[6]),
            "selftest" => k9test::selftest(a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap()),
            "slicecmp" => k9test::slicecmp(a[3].parse().unwrap(), a[4] == "l2"),
            "gpdump" => k9test::gpdump(a[3].parse().unwrap(), a[4].parse().unwrap(), &a[5]),
            "probe" => k9test::probe(&a[3], a[4].parse().unwrap(), a[5].parse().unwrap()),
            _ => panic!("k9 prep|work|selftest|slicecmp|gpdump|probe"),
        },
        _ => panic!("modes: lists | part1 k NSH SH OUT | part23 k FAM2 FAM3 OUT | selftest k"),
    }
}

// ---------------------------------------------------------------------------------------------------------------
fn selftest(k: usize) {
    let c = ctx(k);
    let t = crt_tables();
    // (T1) planted z: targets tgt_q = x + z^{-1} mod q^2; the kernel must pass and the exact CRT must return z
    let m = k - 1 - (k % 2);
    let mut sets: Vec<Vec<u64>> = Vec::new();
    enum_sets(&c, m, &mut |a: &[u64], xl, xh| {
        let lf = classify(&c, a, xl, xh, false);
        if (lf.one || lf.uq) && sets.len() < 3000 {
            sets.push(a.to_vec());
        }
    });
    let mut seed: u64 = 12345;
    let mut ok = 0;
    let mut fails = 0;
    for a in &sets {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let zz: u128 = ((seed as u128) << 40 | (seed >> 20) as u128) | 1; // odd, ~2^100, coprime to small q w.h.p.
        let mask = mask_of(&t, a);
        let f = ftable(&t, mask);
        let mut tgt = t.qs.clone();
        let mut skip = false;
        for (i, &q) in t.qs.iter().enumerate() {
            if mask >> i & 1 == 1 {
                continue;
            }
            let q2 = (q * q) as i64;
            if zz % q as u128 == 0 {
                skip = true;
                break;
            }
            let x: i64 = a.iter().map(|&p| t.invp[i][p as usize] as i64).sum::<i64>() % q2;
            let zi = modinv((zz % q2 as u128) as i64, q2).unwrap();
            tgt[i] = ((x + zi) % q2) as u64;
        }
        if skip {
            continue;
        }
        let s = frac(&t, a, mask, &f, &tgt).unwrap();
        let (z0, _) = z0_exact(&t, a, &tgt).unwrap();
        if frac_survives(s) && z0 == BigInt::from(zz) {
            ok += 1;
        } else {
            fails += 1;
        }
    }
    println!("T1 planted z: {} ok, {} failures (of {} sets)", ok, fails, sets.len());
    // (T1b) random targets: fixed point frac vs exact z0/M on the same sets
    let mut agree = 0;
    let mut bad = 0;
    for a in sets.iter().take(2000) {
        let mask = mask_of(&t, a);
        let f = ftable(&t, mask);
        let tgt = t.qs.clone();
        let s = match frac(&t, a, mask, &f, &tgt) {
            None => {
                if z0_exact(&t, a, &tgt).is_none() {
                    agree += 1;
                } else {
                    bad += 1;
                }
                continue;
            }
            Some(s) => s,
        };
        let (z0, mm) = z0_exact(&t, a, &tgt).unwrap();
        let exact: BigInt = (z0 << 128u32).div_floor(&mm);
        let ex = exact.to_u128().unwrap();
        let d = ex.wrapping_sub(s);
        if d < ERRW {
            agree += 1;
        } else {
            bad += 1;
        }
    }
    println!("T1b frac vs exact CRT: {} agree, {} disagree", agree, bad);
    // (T2) pruned enumeration vs unpruned enumeration on the primes <= 400 (same leaf test)
    let mut c2 = ctx(k);
    let keep_n = c2.pool.iter().filter(|&&p| p <= 400).count();
    c2.pool.truncate(keep_n);
    c2.plo.truncate(keep_n);
    c2.pup.truncate(keep_n);
    c2.psu.truncate(keep_n + 1);
    let mut cnt_dfs = 0u64;
    enum_sets(&c2, m, &mut |a: &[u64], xl, xh| {
        let lf = classify(&c2, a, xl, xh, false);
        if lf.one || lf.uq {
            cnt_dfs += 1;
        }
    });
    let mut cnt_brute = 0u64;
    let mut idx: Vec<usize> = (0..m).collect();
    let base = if k % 2 == 1 { E / 2 } else { 0 };
    if m <= 6 {
        loop {
            let mut s: Vec<u64> = if k % 2 == 1 { vec![2] } else { vec![] };
            let (mut xl, mut xh) = (base, base);
            for &i in &idx {
                s.push(c2.pool[i]);
                xl += c2.plo[i];
                xh += c2.pup[i];
            }
            if xh >= c2.lo && xl <= c2.hi {
                let lf = classify(&c2, &s, xl, xh, false);
                if lf.one || lf.uq {
                    cnt_brute += 1;
                }
            }
            // next combination
            let n = keep_n;
            let mut i = m;
            loop {
                if i == 0 {
                    break;
                }
                i -= 1;
                if idx[i] < n - m + i {
                    idx[i] += 1;
                    for j in i + 1..m {
                        idx[j] = idx[j - 1] + 1;
                    }
                    i = usize::MAX;
                    break;
                }
            }
            if i != usize::MAX {
                break;
            }
        }
        println!("T2 enumeration primes<=400, m={}: dfs={} brute={} {}", m, cnt_dfs, cnt_brute, if cnt_dfs == cnt_brute { "OK" } else { "MISMATCH" });
    } else {
        println!("T2 skipped (m={})", m);
    }
    // (T3) scan() vs full scan on 300 families of each kind
    let fam2 = families(1u128 << 30, c.zl);
    let fam3 = families(3001, c.zl);
    let l1 = build_list(&c, false);
    let l2 = build_list(&c, true);
    let mut sink = std::fs::OpenOptions::new().create(true).append(true).open("/dev/null").unwrap();
    let step2 = (fam2.len() / 300).max(1);
    let step3 = (fam3.len() / 300).max(1);
    let f2s: Vec<Vec<u64>> = fam2.iter().step_by(step2).cloned().collect();
    let f3s: Vec<Vec<u64>> = fam3.iter().step_by(step3).cloned().collect();
    let a2 = part23(&c, &f2s, &l1, false, &mut sink, false);
    let b2 = part23(&c, &f2s, &l1, false, &mut sink, true);
    let a3 = part23(&c, &f3s, &l2, true, &mut sink, false);
    let b3 = part23(&c, &f3s, &l2, true, &mut sink, true);
    println!("T3 scan vs full: II {:?} vs {:?} {}; III {:?} vs {:?} {}", a2, b2, if a2 == b2 { "OK" } else { "MISMATCH" }, a3, b3, if a3 == b3 { "OK" } else { "MISMATCH" });
    println!("families: fam2={} fam3={}  lists: L1uQ={} L2={}", fam2.len(), fam3.len(), l1.len(), l2.len());
    let _ = HashMap::<u8, u8>::new();
}
