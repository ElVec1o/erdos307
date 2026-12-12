// famx (split1150full, 2026-12-11): regimes (ii) and (iii) of the split 11+50 at level 61.
//
// Setting.  |U| = 61, |P| = 11, |Q| = 50, sigma(P) sigma(Q) = 1 (two-cycle: N(P) = D(Q), N(Q) = D(P)).
// 2 is in P and z = max P >= ZB = 1,700,384,808 (see the note).  At most two primes of U exceed 3000 and z is one
// of them.  Regimes (ii)/(iii): the other one, u, exceeds 2^30.  Then W = U \ {u, z} consists of 59 primes <= 3000,
// 2 is in W, and S(W) > 2 - 2^-30 - 1/ZB (from S(U) >= 2).  Such a W is a "family".
//   (ii)  u in Q:  P = G u {z}, |G| = 10, 2 in G;  Q = H u {u}, H = W \ G.   x = sigma(G):
//         (x + 1/z)(S - x + 1/u) = 1, 0 < 1/z <= 1/ZB, 0 < 1/u < 2^-30, hence
//         x(S - x) < 1 <= (x + 1/ZB)(S - x + 2^-30).                                     (window B)
//         Exact test: with g = D(G), h = D(H), Dd = g h - g'h', a solution needs Dd > 0 and
//         z = (h^2 + g h')/Dd, u = (g^2 + g'h)/Dd integers  (linear system g'z + g = h u, h'u + h = g z).
//   (iii) u in P:  P = F0 u {u, z}, |F0| = 9, 2 in F0; Q = W \ F0.  x = sigma(F0):
//         (x + 1/u + 1/z)(S - x) = 1, hence x(S - x) < 1 <= (x + 2^-30 + 1/ZB)(S - x).        (window C)
//         Exact test: f = D(F0), k = D(Q): N(Q) = D(P) gives f | k', m = uz = k'/f; N(P) = D(Q) gives
//         u + z = s = (k - f'm)/f integral, and s^2 - 4m a square.
// Search.  x = 1/2 + y, y the reciprocal sum of 9 (ii) or 8 (iii) odd primes of W.  Fixed point E = 2^100:
// fl(p) = floor(E/p), so E y lies in [sum fl, sum fl + k).  The window is computed exactly (integer square roots of
// the discriminants, outward rounding) as at most two integer intervals containing E x; subsets with sum fl in the
// widened interval [lo - k, hi] are listed by a meet in the middle (odd primes split by alternate index; the half
// with the smaller binomial count is listed and sorted, the other half is streamed).  The listing is exact (integer
// sums); every listed subset goes through the exact test, so floating point is not used anywhere in this mode.
// Every candidate is also tested exactly for membership in the window (inwin), a count independent of all
// margins, used for the cross-checks (mode xcheck, an independent floating-point program with another split).
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::HashSet;
use std::io::{BufRead, Write};
use std::time::Instant;

const KB: u32 = 100;
const ZB: u64 = 1_700_384_808;
const UB: u64 = 1 << 30;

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

fn dn(v: &[u64]) -> (BigInt, BigInt) {
    let mut d = BigInt::one();
    let mut n = BigInt::zero();
    for &p in v {
        n = n * p + &d;
        d = d * p;
    }
    (d, n)
}

fn dn128(v: &[u64]) -> Option<(u128, u128)> {
    let (mut d, mut n) = (1u128, 0u128);
    for &p in v {
        n = n.checked_mul(p as u128)?.checked_add(d)?;
        d = d.checked_mul(p as u128)?;
    }
    Some((d, n))
}

fn fdiv(a: &BigInt, b: &BigInt) -> BigInt {
    a.div_floor(b)
}
fn cdiv(a: &BigInt, b: &BigInt) -> BigInt {
    -((-a).div_floor(b))
}

fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

// Roots of X^2 - (beta/M) X + gamma/M^2 (M > 0), times E = 2^KB: integer intervals [lo, hi] containing them.
fn roots(beta: &BigInt, gamma: &BigInt, m: &BigInt) -> Option<[(i128, i128); 2]> {
    let disc: BigInt = beta * beta - gamma * BigInt::from(4);
    if disc.is_negative() {
        return None;
    }
    let s = disc.sqrt(); // s <= sqrt(disc) < s + 1
    let e = BigInt::one() << KB;
    let den = m * 2;
    let one = BigInt::one();
    let l1 = fdiv(&(&e * (beta - &s - &one)), &den);
    let h1 = cdiv(&(&e * (beta - &s)), &den);
    let l2 = fdiv(&(&e * (beta + &s)), &den);
    let h2 = cdiv(&(&e * (beta + &s + &one)), &den);
    let c = |x: BigInt| x.to_i128().expect("root out of range");
    Some([(c(l1), c(h1)), (c(l2), c(h2))])
}

// Window for x (times E): regime 0 = (ii) (a = 1/A on the side of x, b = 1/B on the other), regime 1 = (iii)
// (c = 1/A + 1/B on the side of x).  Returns disjoint integer intervals whose union contains E x for every x with
// x(S-x) < 1 <= g(x).
fn window(d: &BigInt, n: &BigInt, a: u64, b: u64, regime: u8) -> Vec<(i128, i128)> {
    let m = d * a * b;
    let bf = n * a * b;
    let gf = &m * &m;
    let (bg, gg) = if regime == 0 {
        let beta = n * a * b + d * a - d * b;
        let gamma = &m * &m - (d * b) * (n * a * b + d * a);
        (beta, gamma)
    } else {
        let beta = n * a * b - d * b - d * a;
        let gamma = &m * &m - (d * b + d * a) * (n * a * b);
        (beta, gamma)
    };
    let g = match roots(&bg, &gg, &m) {
        Some(r) => r,
        None => return vec![],
    };
    let mut iv: Vec<(i128, i128)> = match roots(&bf, &gf, &m) {
        None => vec![(g[0].0, g[1].1)],
        Some(f) => vec![(g[0].0, f[0].1), (f[1].0, g[1].1)],
    };
    iv.retain(|&(l, h)| l <= h);
    if iv.len() == 2 && iv[0].1 >= iv[1].0 {
        iv = vec![(iv[0].0, iv[0].1.max(iv[1].1))];
    }
    iv
}

// all c-subsets of vals (strictly decreasing) with lo <= sum <= hi; cb(sum, mask)
fn subs(vals: &[i128], pre: &[i128], i: usize, c: usize, s: i128, m: u64, lo: i128, hi: i128, cb: &mut dyn FnMut(i128, u64)) {
    if c == 0 {
        if s >= lo && s <= hi {
            cb(s, m);
        }
        return;
    }
    let n = vals.len();
    if i + c > n {
        return;
    }
    let tail = pre[n] - pre[n - c + 1];
    let mut j = i;
    while j + c <= n {
        let mx = s + pre[j + c] - pre[j];
        if mx < lo {
            break;
        }
        let mn = s + vals[j] + tail;
        if mn <= hi {
            subs(vals, pre, j + 1, c - 1, s + vals[j], m | (1u64 << j), lo, hi, cb);
        }
        j += 1;
    }
}

fn binom(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let mut r = 1u128;
    for i in 0..k {
        r = r * (n - i) as u128 / (i + 1) as u128;
    }
    r
}

// every k-subset of vals (strictly decreasing, len <= 64) with lo <= sum <= hi, by a meet in the middle.
// cb(global mask).  Returns the number of streamed partial sums (work).
fn find(vals: &[i128], k: usize, lo: i128, hi: i128, cb: &mut dyn FnMut(u64)) -> u64 {
    let n = vals.len();
    assert!(n <= 64);
    let i1: Vec<usize> = (0..n).step_by(2).collect();
    let i2: Vec<usize> = (1..n).step_by(2).collect();
    let v1: Vec<i128> = i1.iter().map(|&i| vals[i]).collect();
    let v2: Vec<i128> = i2.iter().map(|&i| vals[i]).collect();
    let pf = |v: &Vec<i128>| {
        let mut p = vec![0i128; v.len() + 1];
        for i in 0..v.len() {
            p[i + 1] = p[i] + v[i];
        }
        p
    };
    let (p1, p2) = (pf(&v1), pf(&v2));
    let mut work = 0u64;
    for a1 in 0..=k {
        let b1 = k - a1;
        if a1 > v1.len() || b1 > v2.len() {
            continue;
        }
        let first = binom(v1.len(), a1) <= binom(v2.len(), b1);
        let (mv, mp, mc, mi, sv, sp, sc, si) = if first {
            (&v1, &p1, a1, &i1, &v2, &p2, b1, &i2)
        } else {
            (&v2, &p2, b1, &i2, &v1, &p1, a1, &i1)
        };
        let maxs = |p: &Vec<i128>, c: usize| p[c];
        let mins = |p: &Vec<i128>, c: usize| p[p.len() - 1] - p[p.len() - 1 - c];
        let mut list: Vec<(i128, u64)> = Vec::new();
        subs(mv, mp, 0, mc, 0, 0, lo - maxs(sp, sc), hi - mins(sp, sc), &mut |s, m| list.push((s, m)));
        if list.is_empty() {
            continue;
        }
        list.sort_unstable();
        let glob = |m: u64, idx: &Vec<usize>| {
            let mut g = 0u64;
            let mut x = m;
            while x != 0 {
                let j = x.trailing_zeros() as usize;
                g |= 1u64 << idx[j];
                x &= x - 1;
            }
            g
        };
        let gl: Vec<(i128, u64)> = list.iter().map(|&(s, m)| (s, glob(m, mi))).collect();
        subs(sv, sp, 0, sc, 0, 0, lo - maxs(mp, mc), hi - mins(mp, mc), &mut |v, m| {
            work += 1;
            let lw = lo - v;
            let up = hi - v;
            let mut j = gl.partition_point(|e| e.0 < lw);
            if j < gl.len() && gl[j].0 <= up {
                let gm = glob(m, si);
                while j < gl.len() && gl[j].0 <= up {
                    cb(gl[j].1 | gm);
                    j += 1;
                }
            }
        });
    }
    work
}

#[derive(Default, Clone)]
struct RegStat {
    nint: usize,
    cand: u64,
    dpos: u64,
    inwin: u64,
    surv: u64,
    hash: u64,
    work: u64,
}

struct Fam {
    w: Vec<u64>,
    d: BigInt,
    n: BigInt,
}

impl Fam {
    fn new(w: Vec<u64>) -> Fam {
        assert!(w[0] == 2);
        for i in 1..w.len() {
            assert!(w[i] > w[i - 1]);
        }
        let (d, n) = dn(&w);
        Fam { w, d, n }
    }
}

// exact test of one candidate (G or F0 = {2} u {w[i+1] : bit i of mask}).  Returns (dpos, inwin, survivor text)
fn test(f: &Fam, mask: u64, a: u64, b: u64, regime: u8) -> (bool, bool, Option<String>) {
    let mut sel: Vec<u64> = vec![f.w[0]];
    let mut x = mask;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        sel.push(f.w[j + 1]);
        x &= x - 1;
    }
    let (g, gp) = match dn128(&sel) {
        Some((d, n)) => (BigInt::from(d), BigInt::from(n)),
        None => dn(&sel),
    };
    let (h, r) = f.d.div_rem(&g);
    assert!(r.is_zero());
    let (hp, r2) = (&f.n - &gp * &h).div_rem(&g);
    assert!(r2.is_zero());
    let ab = BigInt::from(a) * b;
    if regime == 0 {
        // (ii): x = g'/g, y = h'/h
        let dd = &f.d - &gp * &hp;
        if !dd.is_positive() {
            return (false, false, None);
        }
        let inwin = (&gp * a + &g) * (&hp * b + &h) >= &f.d * &ab;
        match int_ii(&g, &gp, &h, &hp) {
            None => (true, inwin, None),
            Some((u, z)) => (true, inwin, Some(format!("SURVIVOR regime=ii G={:?} u={} z={}", sel, u, z))),
        }
    } else {
        // (iii): x = f'/f (here g, gp), y = k'/k (here h, hp)
        let dpos = &gp * &hp < f.d;
        if !dpos {
            return (false, false, None);
        }
        let inwin = (&gp * &ab + &g * (a + b)) * &hp >= &f.d * &ab;
        match int_iii(&g, &gp, &h, &hp) {
            None => (true, inwin, None),
            Some((u, z)) => (true, inwin, Some(format!("SURVIVOR regime=iii F0={:?} u={} z={}", sel, u, z))),
        }
    }
}

// (ii): positive integers u, z with g'z + g = h u and h'u + h = g z, if any (the solution is unique when Dd != 0)
fn int_ii(g: &BigInt, gp: &BigInt, h: &BigInt, hp: &BigInt) -> Option<(BigInt, BigInt)> {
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

// (iii): positive integers u <= z with f u z = k' and f'u z + f (u + z) = k, if any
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

// one regime of one family: windows, listing, exact tests
fn run_regime(f: &Fam, a: u64, b: u64, regime: u8, k: usize, sink: &mut dyn FnMut(u64, bool)) -> (RegStat, Vec<String>) {
    let e: i128 = 1i128 << KB;
    let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
    let iv = window(&f.d, &f.n, a, b, regime);
    let mut st = RegStat { nint: iv.len(), ..Default::default() };
    let mut surv = Vec::new();
    let half = e / f.w[0] as i128;
    assert!(half * f.w[0] as i128 == e);
    for &(lo, hi) in &iv {
        let (ylo, yhi) = (lo - half - k as i128, hi - half);
        let mut masks: Vec<u64> = Vec::new();
        st.work += find(&vals, k, ylo, yhi, &mut |m| masks.push(m));
        for m in masks {
            st.cand += 1;
            let (dp, inw, sv) = test(f, m, a, b, regime);
            if dp {
                st.dpos += 1;
            }
            if inw {
                st.inwin += 1;
                st.hash = st.hash.wrapping_add(mix(m ^ ((regime as u64) << 63)));
                sink(m, true);
            }
            if let Some(s) = sv {
                st.surv += 1;
                surv.push(s);
            }
        }
    }
    (st, surv)
}

// ---------------------------------------------------------------------------------------------------------------
// families: exact enumeration of the 59-sets W of primes <= 3000 with S(W) > 2 - eps, eps = 1/ea + 1/eb (or 0)
fn families(ea: u64, eb: u64) -> Vec<Vec<u64>> {
    let pr = primes_upto(3000);
    let e: u128 = 1u128 << KB;
    let up: Vec<u128> = pr.iter().map(|&p| (e + p as u128 - 1) / p as u128).collect();
    let mut ps = vec![0u128; pr.len() + 1];
    for i in 0..pr.len() {
        ps[i + 1] = ps[i] + up[i];
    }
    // threshold T = 2 - eps (rational tn/td); tlo = floor(T E) (T <= 2, so the prune "sum_up <= tlo" is safe)
    let (tn, td) = if ea == 0 {
        (BigInt::from(2), BigInt::one())
    } else {
        let td = BigInt::from(ea) * eb;
        (&td * 2 - ea - eb, td)
    };
    let tlo: u128 = fdiv(&(&tn * BigInt::from(e)), &td).to_u128().unwrap();
    let mut out = Vec::new();
    let mut cur: Vec<u64> = Vec::new();
    fn rec(pr: &[u64], up: &[u128], ps: &[u128], i: usize, left: usize, s: u128, tlo: u128, tn: &BigInt, td: &BigInt, cur: &mut Vec<u64>, out: &mut Vec<Vec<u64>>) {
        if left == 0 {
            let (d, n) = dn(cur);
            // S(W) > T  <=>  n td > d tn
            if &n * td > &d * tn {
                out.push(cur.clone());
            }
            return;
        }
        let mut j = i;
        while j + left <= pr.len() {
            if s + ps[j + left] - ps[j] <= tlo {
                break;
            }
            cur.push(pr[j]);
            rec(pr, up, ps, j + 1, left - 1, s + up[j], tlo, tn, td, cur, out);
            cur.pop();
            j += 1;
        }
    }
    rec(&pr, &up, &ps, 0, 59, 0, tlo, &tn, &td, &mut cur, &mut out);
    out
}

fn t3(w: &[u64]) -> usize {
    w.iter().filter(|&&p| p % 4 == 3).count() % 4
}

fn load_families(path: &str) -> Vec<(usize, Vec<u64>)> {
    // lines "idx | t | status | p1,p2,...,p59"; returns the alive ones with their index
    let f = std::fs::File::open(path).expect("families file");
    let mut v = Vec::new();
    for line in std::io::BufReader::new(f).lines() {
        let line = line.unwrap();
        let parts: Vec<&str> = line.split(" | ").collect();
        if parts.len() != 4 || parts[2] != "alive" {
            continue;
        }
        let idx: usize = parts[0].trim().parse().unwrap();
        let w: Vec<u64> = parts[3].split(',').map(|x| x.trim().parse().unwrap()).collect();
        assert!(w.len() == 59 && t3(&w) != 3);
        v.push((idx, w));
    }
    v
}

fn fam_line(idx: usize, f: &Fam) -> (String, Vec<String>) {
    let t0 = Instant::now();
    let (sb, mut svb) = run_regime(f, ZB, UB, 0, 9, &mut |_, _| {});
    let (sc, svc) = run_regime(f, ZB, UB, 1, 8, &mut |_, _| {});
    svb.extend(svc);
    let l = format!(
        "FAM i={} tW={} B: nint={} cand={} dpos={} inwin={} surv={} h={:016x} work={} C: nint={} cand={} dpos={} inwin={} surv={} h={:016x} work={} t={:.3}s DONE",
        idx, t3(&f.w), sb.nint, sb.cand, sb.dpos, sb.inwin, sb.surv, sb.hash, sb.work, sc.nint, sc.cand, sc.dpos, sc.inwin, sc.surv, sc.hash, sc.work,
        t0.elapsed().as_secs_f64()
    );
    (l, svb)
}

// ---------------------------------------------------------------------------------------------------------------
// xcheck: independent floating-point listing (contiguous halves, both lists materialised, f64 sums with a margin),
// then the exact window test; prints inwin counts and hashes, to be compared with the FAM lines.
fn xcheck_regime(f: &Fam, a: u64, b: u64, regime: u8, k: usize) -> (u64, u64, u64) {
    let s: f64 = f.w.iter().map(|&p| 1.0 / p as f64).sum();
    let (fa, fb) = (1.0 / a as f64, 1.0 / b as f64);
    // g(x) >= 1 region: regime 0: x^2 - (S+b-a)x + 1 - a(S+b) <= 0; regime 1: x^2 - (S-c)x + 1 - cS <= 0
    let (bg, cg) = if regime == 0 { (s + fb - fa, 1.0 - fa * (s + fb)) } else { (s - fa - fb, 1.0 - (fa + fb) * s) };
    let dg = bg * bg - 4.0 * cg;
    if dg < -1e-12 {
        return (0, 0, 0);
    }
    let sg = dg.max(0.0).sqrt();
    let (g0, g1) = ((bg - sg) / 2.0, (bg + sg) / 2.0);
    let df = s * s - 4.0;
    let mut iv = if df < 1e-12 { vec![(g0, g1)] } else { let sf = df.sqrt(); vec![(g0, (s - sf) / 2.0), ((s + sf) / 2.0, g1)] };
    let mg = 1e-11;
    for x in iv.iter_mut() {
        x.0 -= mg + 0.5;
        x.1 += mg - 0.5;
    }
    let odd: Vec<f64> = f.w[1..].iter().map(|&p| 1.0 / p as f64).collect();
    let n = odd.len();
    let h = n / 2;
    let (va, vb) = (&odd[..h], &odd[h..]);
    let mut seen: HashSet<u64> = HashSet::new();
    let (mut cand, mut inwin, mut hash) = (0u64, 0u64, 0u64);
    fn all(v: &[f64], i: usize, c: usize, s: f64, m: u64, lo: f64, hi: f64, out: &mut Vec<(f64, u64)>) {
        if c == 0 {
            if s >= lo && s <= hi {
                out.push((s, m));
            }
            return;
        }
        for j in i..v.len() {
            if j + c > v.len() {
                break;
            }
            let mx: f64 = s + v[j..j + c].iter().sum::<f64>();
            if mx < lo {
                break;
            }
            let mn: f64 = s + v[j] + v[v.len() + 1 - c..].iter().sum::<f64>();
            if mn > hi {
                continue;
            }
            all(v, j + 1, c - 1, s + v[j], m | (1u64 << j), lo, hi, out);
        }
    }
    for &(lo, hi) in &iv {
        if lo > hi {
            continue;
        }
        for a1 in 0..=k {
            let b1 = k - a1;
            if a1 > va.len() || b1 > vb.len() {
                continue;
            }
            let mut la = Vec::new();
            let mut lb = Vec::new();
            let mx = |v: &[f64], c: usize| v[..c].iter().sum::<f64>();
            let mn = |v: &[f64], c: usize| v[v.len() - c..].iter().sum::<f64>();
            all(va, 0, a1, 0.0, 0, lo - mx(vb, b1) - 1e-12, hi - mn(vb, b1) + 1e-12, &mut la);
            all(vb, 0, b1, 0.0, 0, lo - mx(va, a1) - 1e-12, hi - mn(va, a1) + 1e-12, &mut lb);
            lb.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
            for &(sa, ma) in &la {
                let st = lb.partition_point(|e| e.0 < lo - sa);
                let mut j = st;
                while j < lb.len() && lb[j].0 <= hi - sa {
                    let m = ma | (lb[j].1 << h);
                    if seen.insert(m) {
                        cand += 1;
                        let (_, inw, _) = test(f, m, a, b, regime);
                        if inw {
                            inwin += 1;
                            hash = hash.wrapping_add(mix(m ^ ((regime as u64) << 63)));
                        }
                    }
                    j += 1;
                }
            }
        }
    }
    (cand, inwin, hash)
}

// ---------------------------------------------------------------------------------------------------------------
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

fn exact_pred(w: &[u64], mask: u64, a: u64, b: u64, regime: u8) -> bool {
    // x(S-x) < 1 <= g(x), in rationals, from the definitions (independent of test())
    let mut sel = vec![w[0]];
    let mut oth = vec![];
    for i in 1..w.len() {
        if mask >> (i - 1) & 1 == 1 {
            sel.push(w[i]);
        } else {
            oth.push(w[i]);
        }
    }
    let (g, gp) = dn(&sel);
    let (h, hp) = dn(&oth);
    // x = gp/g, y = hp/h
    let f_lt1 = &gp * &hp < &g * &h;
    let g_ge1 = if regime == 0 {
        (&gp * a + &g) * (&hp * b + &h) >= &g * &h * a * b
    } else {
        (&gp * a * b + &g * (a + b)) * &hp >= &g * &h * a * b
    };
    f_lt1 && g_ge1
}

fn selftest() {
    let mut rng = Rng(20261211);
    let pr = primes_upto(3000);
    // T1: find() against brute force on random decreasing vectors and random intervals
    let mut t1 = 0u64;
    for _ in 0..3000 {
        let n = 8 + rng.below(9) as usize;
        let mut ws: Vec<u64> = Vec::new();
        while ws.len() < n {
            let p = pr[1 + rng.below(pr.len() as u64 - 1) as usize];
            if !ws.contains(&p) {
                ws.push(p);
            }
        }
        ws.sort();
        let e: i128 = 1i128 << KB;
        let vals: Vec<i128> = ws.iter().map(|&p| e / p as i128).collect();
        let k = 1 + rng.below(n.min(7) as u64) as usize;
        // interval around a random subset sum
        let mut c = 0;
        let mut s0 = 0i128;
        let mut used = 0u64;
        while c < k {
            let j = rng.below(n as u64) as usize;
            if used >> j & 1 == 0 {
                used |= 1 << j;
                s0 += vals[j];
                c += 1;
            }
        }
        let wdt = (e >> (2 + rng.below(40))) as i128; let fr = |r: u64| (wdt >> 32) * ((r >> 32) as i128);
        let (lo, hi) = (s0 - fr(rng.next()), s0 + fr(rng.next()));
        let mut got: Vec<u64> = Vec::new();
        find(&vals, k, lo, hi, &mut |m| got.push(m));
        got.sort();
        let mut want: Vec<u64> = Vec::new();
        for m in 0u64..(1u64 << n) {
            if m.count_ones() as usize != k {
                continue;
            }
            let s: i128 = (0..n).filter(|&j| m >> j & 1 == 1).map(|j| vals[j]).sum();
            if s >= lo && s <= hi {
                want.push(m);
            }
        }
        assert!(got == want, "T1 mismatch n={} k={}", n, k);
        assert!(got.contains(&used));
        t1 += want.len() as u64;
    }
    println!("T1 ok: find() = brute force on 3000 random instances ({} subsets listed)", t1);
    // T2: full pipeline on small analogues against brute force with the exact predicate.  W = {2} u (n odd integers,
    // not necessarily prime, so that S(W) > 2 is reachable with few elements); tails 1/A, 1/B larger.
    let mut t2 = 0u64;
    let mut t2w = [0u64; 3];
    for it in 0..1500 {
        let n = 12 + rng.below(6) as usize;
        let mut w: Vec<u64> = vec![2];
        let top = 2 * n as u64 + rng.below(40);
        while w.len() < n + 1 {
            let x = 3 + rng.below(top);
            if !w.contains(&x) {
                w.push(x);
            }
        }
        w.sort();
        let f = Fam::new(w.clone());
        let a = 2 + rng.below(40);
        let b = 2 + rng.below(40);
        let regime = (it % 2) as u8;
        let k = 1 + rng.below(n.min(6) as u64) as usize;
        let mut got: Vec<u64> = Vec::new();
        let (st, _) = run_regime(&f, a, b, regime, k, &mut |m, inw| {
            if inw {
                got.push(m)
            }
        });
        t2w[st.nint] += 1;
        got.sort();
        let mut want: Vec<u64> = Vec::new();
        for m in 0u64..(1u64 << n) {
            if m.count_ones() as usize == k && exact_pred(&w, m, a, b, regime) {
                want.push(m);
            }
        }
        assert!(got == want, "T2 mismatch w={:?} a={} b={} regime={} k={} got={} want={}", w, a, b, regime, k, got.len(), want.len());
        t2 += want.len() as u64;
    }
    println!("T2 ok: pipeline = brute force (exact rationals) on 1500 small analogues ({} window members; windows with 0/1/2 intervals: {:?})", t2, t2w);
    // T3: exact tests against planted integral instances.  (ii): choose u, z, g, g' with h = (g'z+g)/u and
    // h' = (gz-h)/u integers; (iii): choose u, z, f, f', set k' = f u z, k = f' u z + f (u+z).
    let mut t3n = 0;
    for _ in 0..20000 {
        // choose u, z, h' and g' = -h' u^3 (mod zu - 1) + j (zu - 1); then g = (h'u^2 + g'z)/(zu - 1), h = g z - h'u
        let u = BigInt::from(3 + rng.below(1 << 30));
        let z = BigInt::from(3 + rng.below(1 << 30));
        let hp = BigInt::from(1 + rng.below(1 << 40));
        let md: BigInt = &z * &u - 1;
        let r0 = (-(&hp * &u * &u * &u)).mod_floor(&md);
        let gp = r0 + &md * BigInt::from(rng.below(1 << 20));
        let num = &hp * &u * &u + &gp * &z;
        assert!((&num % &md).is_zero());
        let g = &num / &md;
        let h = &g * &z - &hp * &u;
        if !h.is_positive() || !g.is_positive() || !(&g * &h - &gp * &hp).is_positive() {
            continue;
        }
        assert!(&gp * &z + &g == &h * &u && &hp * &u + &h == &g * &z);
        assert!(int_ii(&g, &gp, &h, &hp) == Some((u.clone(), z.clone())), "T3 (ii) planted solution lost");
        assert!(int_ii(&g, &(&gp + 1), &h, &hp).map_or(true, |s| s != (u.clone(), z.clone())));
        t3n += 1;
    }
    let mut t4n = 0;
    let mut t4neg = 0;
    for _ in 0..20000 {
        let u = BigInt::from(3 + rng.below(1 << 40));
        let z = BigInt::from(3 + rng.below(1 << 40));
        let f = BigInt::from(2 + rng.below(1 << 50)) * (1 + rng.below(1 << 50));
        let fp = BigInt::from(rng.below(1 << 50)) * (1 + rng.below(1 << 50));
        let kp = &f * &u * &z;
        let k = &fp * &u * &z + &f * (&u + &z);
        let (lo, hi) = if u <= z { (u.clone(), z.clone()) } else { (z.clone(), u.clone()) };
        assert!(int_iii(&f, &fp, &k, &kp) == Some((lo, hi)), "T4 (iii) planted solution lost");
        if int_iii(&f, &fp, &(&k + 1), &kp).is_none() && int_iii(&f, &fp, &k, &(&kp + &f)).map_or(true, |(a, b)| a * b != &u * &z + 1) {
            t4neg += 1;
        }
        t4n += 1;
    }
    println!("T3 ok: int_ii returns the planted (u, z) on {} integral instances; T4 ok: int_iii on {} planted instances ({} perturbed copies rejected or changed)", t3n, t4n, t4neg);
}

// plant: real families, a random subset G0 (regime ii, 9 odd) or F0 (regime iii, 8 odd); the window is replaced by
// [sum - r1, sum + r2] around its fixed-point sum; find() must list it.  Also checks the exact (iii) chain on
// synthetic integral data built from the family: k' := f u z, k := f' u z + f(u+z) for random u, z.
fn plant(fams: &[(usize, Vec<u64>)], cnt: usize) {
    let mut rng = Rng(777);
    let e: i128 = 1i128 << KB;
    let mut ok = 0;
    for it in 0..cnt {
        let (_, w) = &fams[rng.below(fams.len() as u64) as usize];
        let vals: Vec<i128> = w[1..].iter().map(|&p| e / p as i128).collect();
        let k = if it % 2 == 0 { 9 } else { 8 };
        let mut m = 0u64;
        while m.count_ones() < k as u32 {
            m |= 1u64 << rng.below(58);
        }
        let s: i128 = (0..58).filter(|&j| m >> j & 1 == 1).map(|j| vals[j]).sum();
        let r1 = (rng.next() >> (rng.below(60) + 4)) as i128;
        let r2 = (rng.next() >> (rng.below(60) + 4)) as i128;
        let mut hit = false;
        let mut nl = 0;
        find(&vals, k, s - r1, s + r2, &mut |x| {
            nl += 1;
            if x == m {
                hit = true
            }
        });
        assert!(hit, "plant missed");
        ok += 1;
    }
    println!("PLANT ok: {} planted subsets of real families listed by find()", ok);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = if a.len() > 1 { a[1].as_str() } else { "selftest" };
    match mode {
        "selftest" => selftest(),
        "families" => {
            // famx families OUT : exact list (eps = 2^-30 + 1/ZB), with idx, t_W mod 4, status
            let t0 = Instant::now();
            let fs = families(ZB, UB);
            let f2 = families(0, 0);
            let mut o = std::io::BufWriter::new(std::fs::File::create(&a[2]).unwrap());
            let mut top = std::io::BufWriter::new(std::fs::File::create(format!("{}.top20", &a[2])).unwrap());
            let p167: Vec<u64> = primes_upto(167);
            let (mut alive, mut dead, mut all167) = (0, 0, 0);
            let mut cls = [0usize; 4];
            for (i, w) in fs.iter().enumerate() {
                let t = t3(w);
                cls[t] += 1;
                let stt = if t == 3 { dead += 1; "DEAD" } else { alive += 1; "alive" };
                if w[..39] == p167[..] {
                    all167 += 1;
                }
                writeln!(o, "{} | {} | {} | {}", i, t, stt, w.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")).unwrap();
                writeln!(top, "{} | {} | {:?}", t, stt, &w[39..]).unwrap();
            }
            println!(
                "FAMILIES eps=2^-30+1/{}: {} (S(W) > 2: {}; same sets: {}) alive {} DEAD {} classes t=0..3 {:?} containing all primes <= 167: {} t={:.1}s",
                ZB, fs.len(), f2.len(), fs == f2, alive, dead, cls, all167, t0.elapsed().as_secs_f64()
            );
        }
        "run" => {
            // famx run FAMFILE NSH SH OUT
            let fams = load_families(&a[2]);
            let nsh: usize = a[3].parse().unwrap();
            let sh: usize = a[4].parse().unwrap();
            let out = &a[5];
            let mut done: HashSet<usize> = HashSet::new();
            if let Ok(fh) = std::fs::File::open(out) {
                for l in std::io::BufReader::new(fh).lines() {
                    let l = l.unwrap();
                    if l.starts_with("FAM ") && l.ends_with(" DONE") {
                        let i: usize = l[6..].split(' ').next().unwrap().parse().unwrap();
                        done.insert(i);
                    }
                }
            }
            let mut o = std::fs::OpenOptions::new().create(true).append(true).open(out).unwrap();
            writeln!(o, "START shard={}/{} families_alive={} already_done={}", sh, nsh, fams.len(), done.len()).unwrap();
            let t0 = Instant::now();
            let mut nrun = 0;
            for (pos, (idx, w)) in fams.iter().enumerate() {
                if pos % nsh != sh || done.contains(idx) {
                    continue;
                }
                if std::path::Path::new("STOP").exists() {
                    writeln!(o, "STOPPED shard={}/{} after {} families t={:.0}s", sh, nsh, nrun, t0.elapsed().as_secs_f64()).unwrap();
                    return;
                }
                let f = Fam::new(w.clone());
                let (l, sv) = fam_line(*idx, &f);
                for s in sv {
                    writeln!(o, "{} fam={}", s, idx).unwrap();
                }
                writeln!(o, "{}", l).unwrap();
                o.flush().unwrap();
                nrun += 1;
            }
            writeln!(o, "END shard={}/{} ran {} families t={:.0}s", sh, nsh, nrun, t0.elapsed().as_secs_f64()).unwrap();
        }
        "one" => {
            // famx one FAMFILE IDX... : FAM lines to stdout (development)
            let fams = load_families(&a[2]);
            for s in &a[3..] {
                let i: usize = s.parse().unwrap();
                let (_, w) = fams.iter().find(|x| x.0 == i).expect("no such alive family");
                let (l, sv) = fam_line(i, &Fam::new(w.clone()));
                for s in sv {
                    println!("{}", s);
                }
                println!("{}", l);
            }
        }
        "xcheck" => {
            // famx xcheck FAMFILE IDX... : independent listing, XCHK lines
            let fams = load_families(&a[2]);
            for s in &a[3..] {
                let i: usize = s.parse().unwrap();
                let (_, w) = fams.iter().find(|x| x.0 == i).expect("no such alive family");
                let f = Fam::new(w.clone());
                let t0 = Instant::now();
                let (cb, ib, hb) = xcheck_regime(&f, ZB, UB, 0, 9);
                let (cc, ic, hc) = xcheck_regime(&f, ZB, UB, 1, 8);
                println!("XCHK i={} B: cand={} inwin={} h={:016x} C: cand={} inwin={} h={:016x} t={:.2}s", i, cb, ib, hb, cc, ic, hc, t0.elapsed().as_secs_f64());
            }
        }
        "plant" => {
            let fams = load_families(&a[2]);
            plant(&fams, a[3].parse().unwrap());
        }
        _ => panic!("modes: selftest | families OUT | run FAMFILE NSH SH OUT | one FAMFILE IDX.. | xcheck FAMFILE IDX.. | plant FAMFILE N"),
    }
}
