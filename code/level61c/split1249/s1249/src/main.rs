// s1249 (split1249, 2026-12-12): full exclusion of the split 12+49 at level 61.
//
// |U| = 61, |P| = 12, |Q| = 49, sigma(P) sigma(Q) = 1.  Facts (bounds.gp, by hand): 2 is in Q (parity); z = max P >=
// ZB = 96,737,070 (12 (Z-1)^11 < 2*3*...*227); at most two primes of U exceed 3000 (T_58 + 3/3001 < 2); all primes
// <= 167 are in U (cor:l61n167).  u = the prime of U \ {z} above 3000, if any.  Exhaustive cases:
//   A: no u, or u in Q with u <= 2^30        -> z-CRT over items (A_in, X)            (casea.rs)
//   B: u in Q, u > 2^30                      -> famx regime (ii), k = 11 odd, no 1/2 offset, (a, b) = (ZB, 2^30)
//   C: u in P (u >= 3001)                    -> famx regime (iii), k = 10 odd, no offset, (a, b) = (3001, ZB),
//                                               exact mod p^2 cascade (Q has no tail), then int_iii.
mod casea;
mod fam;
use casea::*;
use fam::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::HashSet;
use std::io::{BufRead, Write};
use std::time::Instant;

const ZB1150: u64 = 1_700_384_808;
const ZB: u64 = 96_737_070;
const UB30: u64 = 1 << 30;
const UC: u64 = 3001;

// ---------------------------------------------------------------------------------------------------------------
// case C: tail-free cascade.  For p in F0 (= P minus its two tails, all primes <= 3000) and Q = W \ F0 (no tail):
// sigma(Q) = p (mod p^2).  sigma(Q) mod p^2 = sigma(W \ {p}) - sigma(F0 \ {p}) mod p^2, from tables.
pub struct CTab {
    p: Vec<u64>,
    m: Vec<u64>,
    sw: Vec<u64>,
    inv: Vec<Vec<u64>>,
}
impl CTab {
    pub fn new(w: &[u64]) -> CTab {
        let n = w.len() - 1;
        let mut p = vec![];
        let mut m = vec![];
        let mut sw = vec![];
        let mut inv = vec![];
        for i in 0..n {
            let pi = w[i + 1];
            let mm = pi * pi;
            let row: Vec<u64> = (0..n).map(|j| if j == i { 0 } else { inv_mod(w[j + 1] % mm, mm).unwrap() }).collect();
            let mut s = inv_mod(w[0] % mm, mm).unwrap();
            for j in 0..n {
                if j != i {
                    s = (s + row[j]) % mm;
                }
            }
            p.push(pi);
            m.push(mm);
            sw.push(s);
            inv.push(row);
        }
        CTab { p, m, sw, inv }
    }
    // residue of sigma(W \ F0) mod p_i^2 (i in mask)
    #[inline]
    pub fn resid(&self, mask: u64, i: usize) -> u64 {
        let mm = self.m[i];
        let row = &self.inv[i];
        let mut s = 0u64;
        let mut y = mask & !(1u64 << i);
        while y != 0 {
            let jj = y.trailing_zeros() as usize;
            s += row[jj];
            y &= y - 1;
        }
        (self.sw[i] + 64 * mm - s % mm) % mm
    }
    // true iff the congruence holds at every p of F0 (largest p first)
    #[inline]
    pub fn cascade(&self, mask: u64) -> bool {
        let mut x = mask;
        while x != 0 {
            let i = 63 - x.leading_zeros() as usize;
            if self.resid(mask, i) != self.p[i] {
                return false;
            }
            x &= !(1u64 << i);
        }
        true
    }
}

#[derive(Default, Clone)]
struct CStat {
    nint: usize,
    cand: u64,
    casc: u64,
    dpos: u64,
    surv: u64,
    hash: u64,
    work: u64,
}

fn run_c(f: &Fam, a: u64, b: u64, k: usize, sink: &mut dyn FnMut(u64)) -> (CStat, Vec<String>) {
    let e: i128 = 1i128 << KB;
    let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
    let iv = window(&f.d, &f.n, a, b, 1);
    let ct = CTab::new(&f.w);
    let mut st = CStat { nint: iv.len(), ..Default::default() };
    let mut sv = vec![];
    for &(lo, hi) in &iv {
        let mut passm = vec![];
        st.work += find(&vals, k, lo - k as i128, hi, &mut |m| {
            st.cand += 1;
            st.hash = st.hash.wrapping_add(mix(m ^ (1u64 << 63)));
            sink(m);
            if ct.cascade(m) {
                passm.push(m);
            }
        });
        for m in passm {
            st.casc += 1;
            let (dp, _inw, s) = test(f, m, a, b, 1, false);
            if dp {
                st.dpos += 1;
            }
            if let Some(s) = s {
                st.surv += 1;
                sv.push(s);
            }
        }
    }
    (st, sv)
}

fn famc_line(idx: usize, f: &Fam) -> (String, Vec<String>) {
    let t0 = Instant::now();
    let (s, sv) = run_c(f, UC, ZB, 10, &mut |_| {});
    (format!("FAMC i={} tW={} nint={} cand={} casc={} dpos={} surv={} h={:016x} work={} t={:.3}s DONE", idx, t3(&f.w), s.nint, s.cand, s.casc, s.dpos, s.surv, s.hash, s.work, t0.elapsed().as_secs_f64()), sv)
}

fn famb_line(idx: usize, f: &Fam) -> (String, Vec<String>) {
    let t0 = Instant::now();
    let (s, sv) = run_regime(f, ZB, UB30, 0, 11, false, &mut |_, _| {});
    (format!("FAMB i={} tW={} nint={} cand={} dpos={} inwin={} surv={} h={:016x} work={} t={:.3}s DONE", idx, t3(&f.w), s.nint, s.cand, s.dpos, s.inwin, s.surv, s.hash, s.work, t0.elapsed().as_secs_f64()), sv)
}

// the 11+50 line, through the generalised code path (gate)
fn fam1150_line(idx: usize, f: &Fam) -> String {
    let (sb, _) = run_regime(f, ZB1150, UB30, 0, 9, true, &mut |_, _| {});
    let (sc, _) = run_regime(f, ZB1150, UB30, 1, 8, true, &mut |_, _| {});
    format!(
        "FAM i={} tW={} B: nint={} cand={} dpos={} inwin={} surv={} h={:016x} work={} C: nint={} cand={} dpos={} inwin={} surv={} h={:016x} work={}",
        idx, t3(&f.w), sb.nint, sb.cand, sb.dpos, sb.inwin, sb.surv, sb.hash, sb.work, sc.nint, sc.cand, sc.dpos, sc.inwin, sc.surv, sc.hash, sc.work
    )
}

// independent floating-point listing (famx xcheck, with the offset as a parameter)
fn xcheck_regime(f: &Fam, a: u64, b: u64, regime: u8, k: usize, off2: bool) -> (u64, u64, u64) {
    let s: f64 = f.w.iter().map(|&p| 1.0 / p as f64).sum();
    let (fa, fb) = (1.0 / a as f64, 1.0 / b as f64);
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
    let off = if off2 { 0.5 } else { 0.0 };
    for x in iv.iter_mut() {
        x.0 -= mg + off;
        x.1 += mg - off;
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
                        let (_, inw, _) = test(f, m, a, b, regime, off2);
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
fn selftest() {
    let mut rng = Rng(20261212);
    let pr = primes_upto(3000);
    // T1: find() against brute force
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
        let k = 1 + rng.below(n.min(12) as u64) as usize;
        let k = k.min(n);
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
        let wdt = (e >> (2 + rng.below(40))) as i128;
        let fr = |r: u64| (wdt >> 32) * ((r >> 32) as i128);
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
    println!("T1 ok: find() = brute force on 3000 random instances, k up to 12 ({} subsets listed)", t1);
    // T2: pipeline (window + find + exact window test) = brute force with the exact predicate, both offsets
    for &off2 in &[true, false] {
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
            let k = 1 + rng.below(n.min(8) as u64) as usize;
            let mut got: Vec<u64> = Vec::new();
            let (st, _) = run_regime(&f, a, b, regime, k, off2, &mut |m, inw| {
                if inw {
                    got.push(m)
                }
            });
            t2w[st.nint] += 1;
            got.sort();
            let mut want: Vec<u64> = Vec::new();
            for m in 0u64..(1u64 << n) {
                if m.count_ones() as usize == k && exact_pred(&w, m, a, b, regime, off2) {
                    want.push(m);
                }
            }
            assert!(got == want, "T2 mismatch off2={} w={:?} a={} b={} regime={} k={}", off2, w, a, b, regime, k);
            t2 += want.len() as u64;
        }
        println!("T2 ok (off2={}): pipeline = brute force (exact rationals) on 1500 small analogues ({} window members; 0/1/2 intervals: {:?})", off2, t2, t2w);
    }
    // T2C: production path of case C (run_c listing) = brute force of the window superset, and cascade = definition
    {
        let mut tot = 0u64;
        let mut cpass = 0u64;
        for _ in 0..800 {
            let n = 12 + rng.below(6) as usize;
            let mut w: Vec<u64> = vec![2];
            while w.len() < n + 1 {
                let x = pr[1 + rng.below(40) as usize];
                if !w.contains(&x) {
                    w.push(x);
                }
            }
            w.sort();
            let f = Fam::new(w.clone());
            let a = 2 + rng.below(40);
            let b = 2 + rng.below(40);
            let k = 1 + rng.below(n.min(8) as u64) as usize;
            let mut got: Vec<u64> = vec![];
            run_c(&f, a, b, k, &mut |m| got.push(m));
            let gs: HashSet<u64> = got.iter().cloned().collect();
            assert!(gs.len() == got.len());
            let ct = CTab::new(&w);
            for m in 0u64..(1u64 << n) {
                if m.count_ones() as usize != k {
                    continue;
                }
                if exact_pred(&w, m, a, b, 1, false) {
                    assert!(gs.contains(&m), "T2C: window member not listed");
                    tot += 1;
                }
                // cascade = the congruences computed from rationals
                let (sel, oth): (Vec<u64>, Vec<u64>) = {
                    let mut s = vec![];
                    let mut o = vec![w[0]];
                    for i in 1..w.len() {
                        if m >> (i - 1) & 1 == 1 { s.push(w[i]) } else { o.push(w[i]) }
                    }
                    (s, o)
                };
                let (dq, nq) = dn(&oth);
                let def = sel.iter().all(|&p| {
                    let mm = BigInt::from(p * p);
                    // nq/dq = p (mod p^2)  <=>  nq = p dq (mod p^2)
                    (&nq - &dq * p).mod_floor(&mm).is_zero()
                });
                let c = ct.cascade(m);
                assert!(c == def, "T2C: cascade != definition");
                if c {
                    cpass += 1;
                }
            }
        }
        println!("T2C ok: run_c lists every exact window member ({}) on 800 small analogues; cascade = congruences from rationals on all subsets ({} pass)", tot, cpass);
    }
    // T3/T4 (famx): planted integral instances for int_ii / int_iii
    let mut t3n = 0;
    for _ in 0..20000 {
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
        use num_traits::Signed;
        if !h.is_positive() || !g.is_positive() || !(&g * &h - &gp * &hp).is_positive() {
            continue;
        }
        assert!(int_ii(&g, &gp, &h, &hp) == Some((u.clone(), z.clone())), "T3 planted solution lost");
        t3n += 1;
    }
    let mut t4n = 0;
    for _ in 0..20000 {
        let u = BigInt::from(3 + rng.below(1 << 40));
        let z = BigInt::from(3 + rng.below(1 << 40));
        let f = BigInt::from(2 + rng.below(1 << 50)) * (1 + rng.below(1 << 50));
        let fp = BigInt::from(rng.below(1 << 50)) * (1 + rng.below(1 << 50));
        let kp = &f * &u * &z;
        let k = &fp * &u * &z + &f * (&u + &z);
        let (lo, hi) = if u <= z { (u.clone(), z.clone()) } else { (z.clone(), u.clone()) };
        assert!(int_iii(&f, &fp, &k, &kp) == Some((lo, hi)), "T4 planted solution lost");
        t4n += 1;
    }
    println!("T3 ok: int_ii returns planted (u,z) on {} instances; T4 ok: int_iii on {} planted instances", t3n, t4n);
    // T5: case-A kernel against brute force over all z < M, on toy Q0 (small subsets of the primes <= 167, M <= ~1e7)
    let ctx = ACtx::new(ZB);
    let mut t5 = (0u64, 0u64, 0u64);
    for _ in 0..1500 {
        // toy: Q0 = {2} u two or three random odd primes <= 23 (M <= 3e6); A_in = random odd primes <= 167 not in Q0; X random pool primes
        let mut q0: Vec<usize> = vec![0];
        let nq = 2 + rng.below(2) as usize;
        while q0.len() < nq + 1 {
            let i = 1 + rng.below(8) as usize;
            if !q0.contains(&i) {
                q0.push(i);
            }
        }
        q0.sort();
        let na = 3 + rng.below(8) as usize;
        let mut ain: Vec<usize> = vec![];
        while ain.len() < na {
            let i = 1 + rng.below(38) as usize;
            if !q0.contains(&i) && !ain.contains(&i) {
                ain.push(i);
            }
        }
        ain.sort();
        let j = rng.below(4) as usize;
        let mut x: Vec<usize> = vec![];
        while x.len() < j {
            let i = rng.below(ctx.pool.len() as u64) as usize;
            if !x.contains(&i) {
                x.push(i);
            }
        }
        x.sort();
        // setup through the production function, then restrict Q0 (beta/cq recomputed for the toy Q0)
        let mut mask = 0u64;
        for &i in &ain {
            mask |= 1 << i;
        }
        let mut st = toy_setup(&ctx, &ain, &q0);
        st.j = x.len();
        let mm: u64 = q0.iter().map(|&q| ctx.m2[q]).product();
        if mm > 3_000_000 {
            continue;
        }
        let a: Vec<u64> = ctx.aset(&st, &x);
        let (da, na_) = dn(&a);
        // residues of N(A), D(A) mod q^2 (exact, from the bigints), then the definition for every z < M:
        // (N(A) z + D(A)) = q D(A) z (mod q^2)  <=>  sigma(A) + 1/z = q (mod q^2)
        let res: Vec<(u64, u64, u64, u64)> = q0
            .iter()
            .map(|&q| {
                let m = ctx.m2[q];
                let r = |b: &BigInt| b.mod_floor(&BigInt::from(m)).iter_u64_digits().next().unwrap_or(0);
                (m, ctx.small[q], r(&na_), r(&da))
            })
            .collect();
        let mut sols = vec![];
        for z in 1..mm {
            let ok = res.iter().all(|&(m, q, n, d)| {
                let zz = z % m;
                (n * zz + d) % m == (d * zz % m) * q % m
            });
            if ok {
                sols.push(z);
            }
        }
        match ctx.kernel(&st, &x) {
            None => {
                assert!(sols.is_empty(), "T5: kernel rejects but brute force finds {:?}", sols);
                t5.0 += 1;
            }
            Some(acc) => {
                assert!(sols.len() == 1, "T5: kernel passes, brute force finds {:?}", sols);
                let (z0, _) = ctx.crt_exact(&st, &x, acc);
                assert!(z0 == BigInt::from(sols[0]));
                let fz = (((sols[0] as u128) << 64) / mm as u128) as u64;
                assert!(fz.wrapping_sub(acc) < 64);
                t5.1 += 1;
            }
        }
        t5.2 += 1;
        let _ = mask;
    }
    println!("T5 ok: case-A kernel = brute force over all z < M on {} toy instances ({} rejected, {} with the unique z found)", t5.2, t5.0, t5.1);
    // T6: planted z through the production item path (real items; beta overridden so that z is the CRT solution)
    let als: Vec<Vec<u64>> = (0..=4).map(|j| ctx.ain_list(j)).collect();
    let mut t6 = 0;
    let mut t6pass = 0;
    for jj in 0..=4usize {
        let al = &als[jj];
        let mut tries = 0;
        while tries < 100 {
            let mask = al[rng.below(al.len() as u64) as usize];
            let mut st = ctx.setup(jj, mask);
            let mut items: Vec<(Vec<usize>, i128, f64)> = vec![];
            let mut cnt = 0u64;
            ctx.xenum(&st, &mut |x, xs, l| {
                cnt += 1;
                if items.len() < 4 && (cnt % 7 == 1) {
                    items.push((x.to_vec(), xs, l));
                }
            });
            for (x, xs, l) in items {
                let ex = ctx.lnratio(&st, xs, l);
                assert!(ex < 0.0);
                // planted z: random in [3001, zmax_est] where zmax_est = M e^ex (well inside the threshold), or near it
                let mm: BigInt = st.q0.iter().map(|&q| BigInt::from(ctx.m2[q])).product();
                let f = ex.exp() * (0.999 * (rng.below(1000) as f64 + 1.0) / 1000.0);
                let fb = (f * 1e15) as u64;
                let mut z: BigInt = &mm * fb / 1_000_000_000_000_000u64 + 3001 + rng.below(1 << 20);
                // z must be a unit mod each q
                while st.q0.iter().any(|&q| (&z % ctx.small[q]).is_zero()) {
                    z += 1;
                }
                let st_save = st.beta;
                for &q in &st.q0 {
                    let m = ctx.m2[q];
                    let zi = inv_mod((&z % m).iter_u64_digits().next().unwrap_or(0), m).unwrap();
                    let mut b = zi;
                    for &xi in &x {
                        b = (b + ctx.pinv[q][xi] as u64) % m;
                    }
                    st.beta[q] = b;
                }
                let acc = ctx.kernel(&st, &x).expect("planted must not be rejected");
                let thr = ACtx::threshold(ex);
                assert!(ACtx::passes(acc, thr), "T6: planted z not passed");
                // exact CRT must give z (crt_exact also re-checks the congruences with the planted beta? no: it uses A;
                // so only the CRT value is checked here)
                let mut z0 = BigInt::zero();
                for &q in &st.q0 {
                    let m = ctx.m2[q];
                    let mut w = st.beta[q] + x.len() as u64 * m;
                    for &xi in &x {
                        w -= ctx.pinv[q][xi] as u64;
                    }
                    let v = inv_mod(w % m, m).unwrap() * st.cq[q] % m;
                    z0 += (&mm / m) * v;
                }
                z0 = z0.mod_floor(&mm);
                assert!(z0 == z, "T6: CRT does not return the planted z");
                st.beta = st_save;
                t6 += 1;
                t6pass += 1;
            }
            tries += 1;
        }
    }
    println!("T6 ok: {} planted z (prefix of zmax, real items j=0..4) passed the threshold and were returned by the CRT ({} passes)", t6, t6pass);
    // T7: exact factoring stage on synthetic data: D(Q) := D(Q0) D(I) u built first, then (n, d, z0) with n z0 + d = D(Q)
    let mut t7 = 0;
    for _ in 0..2000 {
        let jj = rng.below(5) as usize;
        let al = &als[jj];
        let mask = al[rng.below(al.len() as u64) as usize];
        let st = ctx.setup(jj, mask);
        let mut x: Vec<usize> = vec![];
        while x.len() < jj {
            let i = rng.below(ctx.pool.len() as u64) as usize;
            if !x.contains(&i) {
                x.push(i);
            }
        }
        x.sort();
        let withu = rng.below(2) == 1;
        let ni = 21 - jj - withu as usize;
        let mut ip: Vec<u64> = vec![];
        while ip.len() < ni {
            let i = rng.below(ctx.pool.len() as u64) as usize;
            if !x.contains(&i) && !ip.contains(&ctx.pool[i]) {
                ip.push(ctx.pool[i]);
            }
        }
        let mut u = 0u64;
        if withu {
            u = 3001 + rng.below((1 << 30) - 3001);
            while !is_prime_u64(u) {
                u += 1;
            }
        }
        let q0p: Vec<u64> = st.q0.iter().map(|&i| ctx.small[i]).collect();
        let mut dq = dn(&q0p).0 * dn(&ip).0;
        if withu {
            dq *= u;
        }
        // the synthetic test mirrors exact() after the CRT step
        let z0 = BigInt::from(1 + rng.below(1 << 60));
        let d = (&dq).mod_floor(&z0) + &z0 * rng.below(1000);
        let n = (&dq - &d) / &z0;
        assert!(&n * &z0 + &d == dq);
        let (got_ip, got_u) = factor_stage(&ctx, &st, &x, &(&n * &z0 + &d));
        let mut want = ip.clone();
        want.sort();
        assert!(got_ip == want && got_u == if withu { u } else { 1 }, "T7: factoring stage lost the planted I/u");
        t7 += 1;
    }
    println!("T7 ok: factoring stage of the exact test recovers the planted I and u on {} synthetic instances", t7);
    println!("SELFTEST PASSED");
}

// toy setup for T5: Q0 given explicitly (not the complement of A_in)
fn toy_setup(ctx: &ACtx, ain: &[usize], q0: &[usize]) -> ASetup {
    let mut beta = [0u64; NS];
    let mut cq = [0u64; NS];
    for &q in q0 {
        let mm = ctx.m2[q];
        let mut s = 0u64;
        for &p in ain {
            s = (s + ctx.sinv[q][p] as u64) % mm;
        }
        beta[q] = (ctx.small[q] % mm + mm - s) % mm;
        let mut pm = 1u64;
        for &q2 in q0 {
            if q2 != q {
                pm = pm * (ctx.m2[q2] % mm) % mm;
            }
        }
        cq[q] = inv_mod(pm, mm).unwrap();
    }
    ASetup { j: 0, ain: ain.to_vec(), q0: q0.to_vec(), beta, cq, s_lo: 0, xlo: 0, xhi: 0 }
}

// the factoring step of ACtx::exact, isolated for T7 (same loop)
fn factor_stage(ctx: &ACtx, st: &ASetup, x: &[usize], dq: &BigInt) -> (Vec<u64>, u64) {
    let q0p: Vec<u64> = st.q0.iter().map(|&i| ctx.small[i]).collect();
    let (dq0, _) = dn(&q0p);
    let (c, r) = dq.div_rem(&dq0);
    assert!(r.is_zero());
    let mut c = c;
    let mut ip = vec![];
    for (k, &p) in ctx.pool.iter().enumerate() {
        if x.contains(&k) {
            continue;
        }
        let (qq, rr) = c.div_rem(&BigInt::from(p));
        if rr.is_zero() {
            c = qq;
            ip.push(p);
        }
    }
    use num_traits::ToPrimitive;
    (ip, c.to_u64().unwrap())
}

// ---------------------------------------------------------------------------------------------------------------
// plan: A units (blocks of A_in with item counts), B and C units (blocks of alive families)
fn plan(fb: &str, fc: &str, out: &str) {
    let ctx = ACtx::new(ZB);
    let mut o = std::io::BufWriter::new(std::fs::File::create(out).unwrap());
    for l in &ctx.info {
        writeln!(o, "# {}", l).unwrap();
    }
    let t0 = Instant::now();
    let mut nu = 0;
    let mut tot = 0u64;
    for j in 0..=11usize {
        let al = ctx.ain_list(j);
        let (mut a0, mut cur, mut curn) = (0usize, 0u64, 0usize);
        let (mut jitems, mut jain) = (0u64, 0u64);
        for (i, &mask) in al.iter().enumerate() {
            let st = ctx.setup(j, mask);
            let mut c = 0u64;
            ctx.xenum(&st, &mut |_, _, _| c += 1);
            cur += c;
            curn += 1;
            jitems += c;
            if c > 0 {
                jain += 1;
            }
            if cur >= 3_000_000 || curn >= 20_000 || i + 1 == al.len() {
                writeln!(o, "UNIT A{} j={} a={}..{} items={}", nu, j, a0, i + 1, cur).unwrap();
                nu += 1;
                a0 = i + 1;
                cur = 0;
                curn = 0;
            }
        }
        tot += jitems;
        writeln!(o, "# PLAN j={} ain_listed={} ain_with_items={} items={}", j, al.len(), jain, jitems).unwrap();
        eprintln!("plan j={} ain={} items={} t={:.1}s", j, al.len(), jitems, t0.elapsed().as_secs_f64());
    }
    writeln!(o, "# PLAN A units={} items={}", nu, tot).unwrap();
    for (kind, path, per) in [("B", fb, 100usize), ("C", fc, 50usize)] {
        let fams = load_families(path);
        let mut nk = 0;
        let mut s = 0;
        while s < fams.len() {
            let e = (s + per).min(fams.len());
            writeln!(o, "UNIT {}{} pos={}..{} nfam={}", kind, nk, s, e, e - s).unwrap();
            nk += 1;
            s = e;
        }
        writeln!(o, "# PLAN {} units={} families_alive={}", kind, nk, fams.len()).unwrap();
    }
}

// independent recount of case-A items (f64, cnt.rs-style counting at the last level; same necessary conditions)
fn recount() {
    let pr = primes_upto(3000);
    let small: Vec<f64> = pr[..39].iter().map(|&p| 1.0 / p as f64).collect();
    let pool: Vec<f64> = pr[39..].iter().map(|&p| 1.0 / p as f64).collect();
    let t167: f64 = small.iter().sum();
    let e0 = 2.0 - t167;
    let zi = 1.0 / ZB as f64;
    let mut pp = vec![0.0; pool.len() + 1];
    for i in 0..pool.len() {
        pp[i + 1] = pp[i] + pool[i];
    }
    let smax = t167 + pp[21] + zi;
    let dsc = (smax * smax - 4.0).sqrt();
    let (r1, r2) = ((smax - dsc) / 2.0, (smax + dsc) / 2.0);
    fn cnt(r: &[f64], pre: &[f64], start: usize, j: usize, s: f64, lo: f64, hi: f64) -> u64 {
        let n = r.len();
        if j == 1 {
            // count i >= start with lo <= s + r[i] < hi  (r decreasing)
            let a = start + r[start..].partition_point(|&x| s + x >= hi);
            let b = start + r[start..].partition_point(|&x| s + x >= lo);
            return (b.max(a) - a) as u64;
        }
        let mut c = 0u64;
        let mut i = start;
        while i + j <= n {
            if s + pre[i + j] - pre[i] < lo {
                break;
            }
            if s + r[i] + (pre[n] - pre[n - (j - 1)]) < hi {
                c += cnt(r, pre, i + 1, j - 1, s + r[i], lo, hi);
            }
            i += 1;
        }
        c
    }
    let odd = &small[1..];
    let mut po = vec![0.0; odd.len() + 1];
    for i in 0..odd.len() {
        po[i + 1] = po[i] + odd[i];
    }
    let mut total = 0u64;
    for j in 0..=11usize {
        let c = 11 - j;
        let m = 21 - j;
        let slo = r1 - pp[j] - zi;
        let shi = r2;
        let (mut items, mut nain) = (0u64, 0u64);
        // A_in: c-subsets of odd with sum in [slo, shi]: plain recursion with sum pruning
        fn rec(odd: &[f64], po: &[f64], i: usize, left: usize, s: f64, lo: f64, hi: f64, f: &mut dyn FnMut(f64)) {
            if left == 0 {
                if s >= lo && s <= hi {
                    f(s);
                }
                return;
            }
            let n = odd.len();
            let mut t = i;
            while t + left <= n {
                if s + po[t + left] - po[t] < lo {
                    break;
                }
                rec(odd, po, t + 1, left - 1, s + odd[t], lo, hi, f);
                t += 1;
            }
        }
        rec(odd, &po, 0, c, 0.0, slo - 1e-12, shi + 1e-12, &mut |s| {
            let h = 1.0 / (t167 - s) - s;
            let l = (1.0 / (t167 - s + pp[m]) - s - zi).max(e0 - pp[m] - zi);
            nain += 1;
            if j == 0 {
                if l <= 1e-12 && 0.0 < h + 1e-12 {
                    items += 1;
                }
                return;
            }
            items += cnt(&pool, &pp, 0, j, 0.0, l - 1e-12, h + 1e-12);
        });
        println!("RECOUNT j={} ain_listed={} items={}", j, nain, items);
        total += items;
    }
    println!("RECOUNT total items={}", total);
}

// ---------------------------------------------------------------------------------------------------------------
// production worker: units from the plan, claimed by mkdir claims/<unit>, DONE lines, STOP file
struct Unit {
    id: String,
    kind: char,
    j: usize,
    a0: usize,
    a1: usize,
    items: u64,
}

fn read_plan(path: &str) -> Vec<Unit> {
    let mut v = vec![];
    for l in std::io::BufReader::new(std::fs::File::open(path).unwrap()).lines() {
        let l = l.unwrap();
        if !l.starts_with("UNIT ") {
            continue;
        }
        let p: Vec<&str> = l.split(' ').collect();
        let id = p[1].to_string();
        let kind = id.chars().next().unwrap();
        let kv = |key: &str| -> String { p.iter().find(|s| s.starts_with(key)).unwrap()[key.len()..].to_string() };
        if kind == 'A' {
            let j: usize = kv("j=").parse().unwrap();
            let r = kv("a=");
            let (a0, a1) = r.split_once("..").unwrap();
            v.push(Unit { id, kind, j, a0: a0.parse().unwrap(), a1: a1.parse().unwrap(), items: kv("items=").parse().unwrap() });
        } else {
            let r = kv("pos=");
            let (a0, a1) = r.split_once("..").unwrap();
            v.push(Unit { id, kind, j: 0, a0: a0.parse().unwrap(), a1: a1.parse().unwrap(), items: 0 });
        }
    }
    v
}

fn done_units() -> HashSet<String> {
    let mut s = HashSet::new();
    for e in std::fs::read_dir(".").unwrap() {
        let p = e.unwrap().path();
        if p.extension().map_or(false, |x| x == "out") {
            for l in std::io::BufReader::new(std::fs::File::open(&p).unwrap()).lines() {
                let l = l.unwrap();
                if l.starts_with("DONE unit=") {
                    s.insert(l[10..].split(' ').next().unwrap().to_string());
                }
            }
        }
    }
    s
}

fn work(planf: &str, fb: &str, fc: &str, out: &str, order: &str) {
    let units = read_plan(planf);
    let done = done_units();
    let ctx = ACtx::new(ZB);
    let mut ains: Vec<Option<Vec<u64>>> = vec![None; 12];
    let famb = load_families(fb);
    let famc = load_families(fc);
    let mut o = std::fs::OpenOptions::new().create(true).append(true).open(out).unwrap();
    writeln!(o, "START units={} already_done={} pid={}", units.len(), done.len(), std::process::id()).unwrap();
    std::fs::create_dir_all("claims").unwrap();
    let t00 = Instant::now();
    for kind in order.chars() {
        for u in units.iter().filter(|u| u.kind == kind) {
            if done.contains(&u.id) {
                continue;
            }
            if std::path::Path::new("STOP").exists() {
                writeln!(o, "STOPPED t={:.0}s", t00.elapsed().as_secs_f64()).unwrap();
                return;
            }
            if std::fs::create_dir(format!("claims/{}", u.id)).is_err() {
                continue;
            }
            let t0 = Instant::now();
            let mut surv_found = false;
            match u.kind {
                'A' => {
                    if ains[u.j].is_none() {
                        ains[u.j] = Some(ctx.ain_list(u.j));
                    }
                    let al = ains[u.j].as_ref().unwrap();
                    let mut s = AStat { minmarg: f64::INFINITY, ..Default::default() };
                    let mut lines = vec![];
                    for &mask in &al[u.a0..u.a1] {
                        let st = ctx.setup(u.j, mask);
                        s.nain += 1;
                        ctx.xenum(&st, &mut |x, xs, l| ctx.run_item(&st, x, xs, l, &mut s, &mut lines));
                    }
                    for l in &lines {
                        writeln!(o, "{} unit={}", l, u.id).unwrap();
                    }
                    if s.surv > 0 {
                        surv_found = true;
                    }
                    assert!(s.items == u.items, "unit {}: items {} != plan {}", u.id, s.items, u.items);
                    writeln!(
                        o,
                        "DONE unit={} kind=A j={} a={}..{} nain={} items={} rej={} pass={} st1={} st2={} st3={} surv={} jfail={} minmarg={:.3} kchk={} h={:016x} t={:.2}s",
                        u.id, u.j, u.a0, u.a1, s.nain, s.items, s.rej, s.pass, s.exact[1], s.exact[2], s.exact[3], s.surv, s.jfail, s.minmarg, s.kchk, s.hash, t0.elapsed().as_secs_f64()
                    )
                    .unwrap();
                }
                'B' | 'C' => {
                    let fams = if u.kind == 'B' { &famb } else { &famc };
                    let (mut c1, mut c2, mut sv, mut n) = (0u64, 0u64, 0u64, 0usize);
                    for (idx, w) in &fams[u.a0..u.a1] {
                        let f = Fam::new(w.clone());
                        let (l, svl) = if u.kind == 'B' { famb_line(*idx, &f) } else { famc_line(*idx, &f) };
                        for s in &svl {
                            writeln!(o, "{} fam={} unit={}", s, idx, u.id).unwrap();
                        }
                        sv += svl.len() as u64;
                        let get = |key: &str| -> u64 { l.split(' ').find(|s| s.starts_with(key)).unwrap()[key.len()..].parse().unwrap() };
                        c1 += get("cand=");
                        c2 += if u.kind == 'B' { get("inwin=") } else { get("casc=") };
                        writeln!(o, "{}", l).unwrap();
                        n += 1;
                    }
                    if sv > 0 {
                        surv_found = true;
                    }
                    writeln!(o, "DONE unit={} kind={} pos={}..{} nfam={} cand={} {}={} surv={} t={:.2}s", u.id, u.kind, u.a0, u.a1, n, c1, if u.kind == 'B' { "inwin" } else { "casc" }, c2, sv, t0.elapsed().as_secs_f64()).unwrap();
                }
                _ => panic!(),
            }
            o.flush().unwrap();
            if surv_found {
                std::fs::write("SURVIVOR_FOUND", u.id.as_bytes()).unwrap();
                std::fs::write("STOP", b"survivor").unwrap();
                writeln!(o, "SURVIVOR in unit {}: stopping", u.id).unwrap();
                return;
            }
        }
    }
    writeln!(o, "END t={:.0}s", t00.elapsed().as_secs_f64()).unwrap();
}

fn write_families(fs: &[Vec<u64>], path: &str) -> (usize, usize) {
    let mut o = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    let (mut alive, mut dead) = (0, 0);
    for (i, w) in fs.iter().enumerate() {
        let t = t3(w);
        let stt = if t == 3 { dead += 1; "DEAD" } else { alive += 1; "alive" };
        writeln!(o, "{} | {} | {} | {}", i, t, stt, w.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")).unwrap();
    }
    (alive, dead)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = if a.len() > 1 { a[1].as_str() } else { "selftest" };
    match mode {
        "selftest" => selftest(),
        "families" => {
            // s1249 families OUTB OUTC
            let t0 = Instant::now();
            let fb = families(ZB, UB30);
            let f2 = families(0, 0);
            let p167 = primes_upto(167);
            let all167 = |fs: &Vec<Vec<u64>>| fs.iter().filter(|w| w[..39] == p167[..]).count();
            let (ab, db) = write_families(&fb, &a[2]);
            println!("FAMILIES_B eps=2^-30+1/{}: {} (S(W) > 2: {}; same sets: {}) alive {} DEAD {} with all primes <= 167: {} t={:.1}s", ZB, fb.len(), f2.len(), fb == f2, ab, db, all167(&fb), t0.elapsed().as_secs_f64());
            let fc = families(UC, ZB);
            let (ac, dc) = write_families(&fc, &a[3]);
            println!("FAMILIES_C eps=1/3001+1/{}: {} alive {} DEAD {} with all primes <= 167: {} t={:.1}s", ZB, fc.len(), ac, dc, all167(&fc), t0.elapsed().as_secs_f64());
        }
        "consts" => {
            let ctx = ACtx::new(ZB);
            for l in &ctx.info {
                println!("{}", l);
            }
        }
        "plan" => plan(&a[2], &a[3], &a[4]),
        "recount" => recount(),
        "work" => work(&a[2], &a[3], &a[4], &a[5], if a.len() > 6 { &a[6] } else { "CAB" }),
        "gate" => {
            // s1249 gate FAM1150 STRIDE N : FAM lines (11+50 parameters, generalised code path), without t=
            let fams = load_families(&a[2]);
            let stride: usize = a[3].parse().unwrap();
            let n: usize = a[4].parse().unwrap();
            let mut c = 0;
            for (pos, (idx, w)) in fams.iter().enumerate() {
                if pos % stride != 0 {
                    continue;
                }
                if c >= n {
                    break;
                }
                c += 1;
                println!("{}", fam1150_line(*idx, &Fam::new(w.clone())));
            }
        }
        "one" => {
            // s1249 one B|C FAMFILE IDX...
            let fams = load_families(&a[3]);
            for s in &a[4..] {
                let i: usize = s.parse().unwrap();
                let (_, w) = fams.iter().find(|x| x.0 == i).expect("no such alive family");
                let f = Fam::new(w.clone());
                let (l, sv) = if a[2] == "B" { famb_line(i, &f) } else { famc_line(i, &f) };
                for s in sv {
                    println!("{}", s);
                }
                println!("{}", l);
            }
        }
        "xcheck" => {
            // s1249 xcheck B|C FAMFILE STRIDE N : independent f64 listing + exact window test (B: compare inwin, h)
            let fams = load_families(&a[3]);
            let stride: usize = a[4].parse().unwrap();
            let n: usize = a[5].parse().unwrap();
            let mut c = 0;
            for (pos, (idx, w)) in fams.iter().enumerate() {
                if pos % stride != 0 || c >= n {
                    continue;
                }
                c += 1;
                let f = Fam::new(w.clone());
                if a[2] == "B" {
                    let (cb, ib, hb) = xcheck_regime(&f, ZB, UB30, 0, 11, false);
                    let (s, _) = run_regime(&f, ZB, UB30, 0, 11, false, &mut |_, _| {});
                    println!("XCHKB i={} x: cand={} inwin={} h={:016x} | run: cand={} inwin={} h={:016x} {}", idx, cb, ib, hb, s.cand, s.inwin, s.hash, if ib == s.inwin && hb == s.hash { "AGREE" } else { "DIFFER" });
                } else {
                    // C: every exact window member of the f64 listing must be among run_c's candidates
                    let mut got: HashSet<u64> = HashSet::new();
                    let (s, _) = run_c(&f, UC, ZB, 10, &mut |m| {
                        got.insert(m);
                    });
                    let (cb, ib, _) = xcheck_regime(&f, UC, ZB, 1, 10, false);
                    // inwin among run_c candidates, exactly
                    let mut inw_run = 0u64;
                    for &m in &got {
                        if test(&f, m, UC, ZB, 1, false).1 {
                            inw_run += 1;
                        }
                    }
                    println!("XCHKC i={} x: cand={} inwin={} | run_c: cand={} (distinct {}) inwin={} {}", idx, cb, ib, s.cand, got.len(), inw_run, if ib == inw_run && got.len() as u64 == s.cand { "AGREE" } else { "DIFFER" });
                }
            }
        }
        "cval" => {
            // s1249 cval FAMFILE STRIDE N : case C validation: cascade vs bigint congruences on sampled candidates, and
            // cascade vs the full exact test (int_iii) on all candidates
            let fams = load_families(&a[2]);
            let stride: usize = a[3].parse().unwrap();
            let n: usize = a[4].parse().unwrap();
            let (mut nf, mut ncand, mut nsamp, mut ncasc, mut nint) = (0, 0u64, 0u64, 0u64, 0u64);
            let mut k = 0u64;
            for (pos, (_idx, w)) in fams.iter().enumerate() {
                if pos % stride != 0 || nf >= n {
                    continue;
                }
                nf += 1;
                let f = Fam::new(w.clone());
                let ct = CTab::new(&f.w);
                let mut cands = vec![];
                run_c(&f, UC, ZB, 10, &mut |m| cands.push(m));
                for &m in &cands {
                    ncand += 1;
                    let c = ct.cascade(m);
                    if c {
                        ncasc += 1;
                    }
                    let (_, _, sv) = test(&f, m, UC, ZB, 1, false);
                    if sv.is_some() {
                        nint += 1;
                        assert!(c, "cval: int_iii integral but cascade rejects");
                    }
                    k += 1;
                    if k % 211 == 0 {
                        nsamp += 1;
                        let sel = selected(&f, m, false);
                        let oth: Vec<u64> = f.w.iter().cloned().filter(|p| !sel.contains(p)).collect();
                        let (dq, nq) = dn(&oth);
                        for (bit, &p) in (0..58).filter(|&b| m >> b & 1 == 1).zip(sel.iter()) {
                            let mm = BigInt::from(p * p);
                            let r = (&nq * BigInt::from(inv_mod((&dq % (p * p)).iter_u64_digits().next().unwrap_or(0), p * p).unwrap())).mod_floor(&mm);
                            assert!(r == BigInt::from(ct.resid(m, bit)), "cval: residue mismatch");
                        }
                    }
                }
            }
            println!("CVAL families={} candidates={} cascade_pass={} int_iii_integral={} sampled_residue_checks={} (all residues equal)", nf, ncand, ncasc, nint, nsamp);
        }
        "plant" => {
            // s1249 plant FAMB FAMC N : planted near-solutions through the production B and C paths
            let fb = load_families(&a[2]);
            let fc = load_families(&a[3]);
            let n: usize = a[4].parse().unwrap();
            let mut rng = Rng(4242);
            let (mut okb, mut okc, mut okf) = (0, 0, 0);
            for it in 0..n {
                let isb = it % 2 == 0;
                let fams = if isb { &fb } else { &fc };
                let (_, w) = &fams[rng.below(fams.len() as u64) as usize];
                let f = Fam::new(w.clone());
                let k = if isb { 11 } else { 10 };
                // planted k-subset with x just outside [r-, r+] (within ~1e-9): k-2 random positions, then the best pair
                let sw: f64 = f.w.iter().map(|&p| 1.0 / p as f64).sum();
                let dd = (sw * sw - 4.0).sqrt();
                let below = rng.below(2) == 0;
                let r = if below { (sw - dd) / 2.0 } else { (sw + dd) / 2.0 };
                let v: Vec<f64> = f.w[1..].iter().map(|&p| 1.0 / p as f64).collect();
                let mut best: Option<(f64, u64)> = None;
                for _ in 0..2000 {
                    let mut m0 = 0u64;
                    while m0.count_ones() < (k - 2) as u32 {
                        m0 |= 1u64 << (if rng.below(3) != 0 { let c = 8 + rng.below(10); rng.below(c) } else { rng.below(58) });
                    }
                    let y: f64 = (0..58).filter(|&i| m0 >> i & 1 == 1).map(|i| v[i]).sum();
                    for i in 0..58 {
                        if m0 >> i & 1 == 1 {
                            continue;
                        }
                        for j in i + 1..58 {
                            if m0 >> j & 1 == 1 {
                                continue;
                            }
                            let x = y + v[i] + v[j];
                            let gap = if below { r - x } else { x - r };
                            if gap > 0.0 && best.map_or(true, |b| gap < b.0) {
                                best = Some((gap, m0 | 1u64 << i | 1u64 << j));
                            }
                        }
                    }
                    if best.map_or(false, |b| b.0 < 1e-9) {
                        break;
                    }
                }
                let m = match best {
                    Some((g, m)) if g < 1e-6 => m,
                    _ => continue,
                };
                let sel = selected(&f, m, false);
                {
                    let oth: Vec<u64> = f.w.iter().cloned().filter(|p| !sel.contains(p)).collect();
                    let (g, gp) = dn(&sel);
                    let (h, hp) = dn(&oth);
                    if !(&gp * &hp < &g * &h) {
                        continue;
                    }
                }
                let oth: Vec<u64> = f.w.iter().cloned().filter(|p| !sel.contains(p)).collect();
                let (g, gp) = dn(&sel);
                let (h, hp) = dn(&oth);
                assert!(&gp * &hp < &g * &h);
                // choose tails t = a = b with the planted set inside the window: smallest t with g(x) >= 1 fails
                // for large t; binary search the largest t such that g(x) >= 1, then use (t, t)
                let pred = |t: u64| -> bool {
                    if isb { (&gp * t + &g) * (&hp * t + &h) >= &g * &h * t * t } else { (&gp * t * t + &g * (2 * t)) * &hp >= &g * &h * t * t }
                };
                let (mut lo, mut hi) = (2u64, 1u64 << 40);
                if !pred(lo) {
                    continue;
                }
                while hi - lo > 1 {
                    let mid = (lo + hi) / 2;
                    if pred(mid) { lo = mid } else { hi = mid }
                }
                let t = lo;
                if t < 1_000_000 {
                    continue;
                }
                if isb {
                    let mut hit = false;
                    run_regime(&f, t, t, 0, k, false, &mut |mm, inw| {
                        if mm == m && inw {
                            hit = true
                        }
                    });
                    assert!(hit, "plant B: planted set not listed");
                    okb += 1;
                } else {
                    let mut hit = false;
                    run_c(&f, t, t, k, &mut |mm| {
                        if mm == m {
                            hit = true
                        }
                    });
                    assert!(hit, "plant C: planted set not listed");
                    okc += 1;
                }
                // and through find() with a random window around the planted sum (famx plant)
                let e: i128 = 1i128 << KB;
                let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
                let s: i128 = (0..58).filter(|&j| m >> j & 1 == 1).map(|j| vals[j]).sum();
                let r1 = (rng.next() >> (rng.below(60) + 4)) as i128;
                let r2 = (rng.next() >> (rng.below(60) + 4)) as i128;
                let mut hit = false;
                find(&vals, k, s - r1, s + r2, &mut |x| {
                    if x == m {
                        hit = true
                    }
                });
                assert!(hit);
                okf += 1;
            }
            println!("PLANT ok: {} planted 11-sets found by the B path (window+find+exact inwin), {} planted 10-sets listed by the C path, {} by find() in random windows", okb, okc, okf);
        }
        _ => panic!("modes: selftest | families OUTB OUTC | consts | plan FAMB FAMC OUT | recount | work PLAN FAMB FAMC OUT [ORDER] | gate FAM1150 STRIDE N | one B|C FAM IDX.. | xcheck B|C FAM STRIDE N | cval FAMC STRIDE N | plant FAMB FAMC N"),
    }
}
