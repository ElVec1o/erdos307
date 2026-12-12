// fam.rs (split1249): the per-family window search of famx (split1150full), generalised.
//
// Copied from code/level61c/split1150full/famx/src/main.rs (2026-12-11) with ONE change of substance: a flag
// `off2` says whether the prime 2 is on the selected side (11+50: yes, offset 1/2; 12+49: no, 2 is on the 49-side).
// With off2 = true and the 11+50 parameters every function below computes exactly what famx computes (gate).
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::io::BufRead;

pub const KB: u32 = 100;

pub fn primes_upto(n: u64) -> Vec<u64> {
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

pub fn dn(v: &[u64]) -> (BigInt, BigInt) {
    let mut d = BigInt::one();
    let mut n = BigInt::zero();
    for &p in v {
        n = n * p + &d;
        d = d * p;
    }
    (d, n)
}

pub fn dn128(v: &[u64]) -> Option<(u128, u128)> {
    let (mut d, mut n) = (1u128, 0u128);
    for &p in v {
        n = n.checked_mul(p as u128)?.checked_add(d)?;
        d = d.checked_mul(p as u128)?;
    }
    Some((d, n))
}

pub fn fdiv(a: &BigInt, b: &BigInt) -> BigInt {
    a.div_floor(b)
}
pub fn cdiv(a: &BigInt, b: &BigInt) -> BigInt {
    -((-a).div_floor(b))
}

pub fn mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

fn roots(beta: &BigInt, gamma: &BigInt, m: &BigInt) -> Option<[(i128, i128); 2]> {
    let disc: BigInt = beta * beta - gamma * BigInt::from(4);
    if disc.is_negative() {
        return None;
    }
    let s = disc.sqrt();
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
// (c = 1/A + 1/B on the side of x).  Disjoint integer intervals whose union contains E x for every x with
// x(S-x) < 1 <= g(x).  (verbatim famx)
pub fn window(d: &BigInt, n: &BigInt, a: u64, b: u64, regime: u8) -> Vec<(i128, i128)> {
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

pub fn subs(vals: &[i128], pre: &[i128], i: usize, c: usize, s: i128, m: u64, lo: i128, hi: i128, cb: &mut dyn FnMut(i128, u64)) {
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

pub fn binom(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let mut r = 1u128;
    for i in 0..k {
        r = r * (n - i) as u128 / (i + 1) as u128;
    }
    r
}

// every k-subset of vals (strictly decreasing, len <= 64) with lo <= sum <= hi, meet in the middle (verbatim famx)
pub fn find(vals: &[i128], k: usize, lo: i128, hi: i128, cb: &mut dyn FnMut(u64)) -> u64 {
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
        let (mv, mp, mc, mi, sv, sp, sc, si) = if first { (&v1, &p1, a1, &i1, &v2, &p2, b1, &i2) } else { (&v2, &p2, b1, &i2, &v1, &p1, a1, &i1) };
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
pub struct RegStat {
    pub nint: usize,
    pub cand: u64,
    pub dpos: u64,
    pub inwin: u64,
    pub surv: u64,
    pub hash: u64,
    pub work: u64,
}

pub struct Fam {
    pub w: Vec<u64>,
    pub d: BigInt,
    pub n: BigInt,
}

impl Fam {
    pub fn new(w: Vec<u64>) -> Fam {
        assert!(w[0] == 2);
        for i in 1..w.len() {
            assert!(w[i] > w[i - 1]);
        }
        let (d, n) = dn(&w);
        Fam { w, d, n }
    }
}

// selected set: off2 -> {2} u {w[i+1] : bit i}; else {w[i+1] : bit i} (2 on the other side)
pub fn selected(f: &Fam, mask: u64, off2: bool) -> Vec<u64> {
    let mut sel: Vec<u64> = if off2 { vec![f.w[0]] } else { vec![] };
    let mut x = mask;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        sel.push(f.w[j + 1]);
        x &= x - 1;
    }
    sel
}

// exact test of one candidate.  Returns (dpos, inwin, survivor text).  (famx test() with the selected set generalised)
pub fn test(f: &Fam, mask: u64, a: u64, b: u64, regime: u8, off2: bool) -> (bool, bool, Option<String>) {
    let sel = selected(f, mask, off2);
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

pub fn int_ii(g: &BigInt, gp: &BigInt, h: &BigInt, hp: &BigInt) -> Option<(BigInt, BigInt)> {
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

pub fn int_iii(f: &BigInt, fp: &BigInt, k: &BigInt, kp: &BigInt) -> Option<(BigInt, BigInt)> {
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

// one regime of one family: windows, listing (masks to `sink` BEFORE testing when `full` is false)
pub fn run_regime(f: &Fam, a: u64, b: u64, regime: u8, k: usize, off2: bool, sink: &mut dyn FnMut(u64, bool)) -> (RegStat, Vec<String>) {
    let e: i128 = 1i128 << KB;
    let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
    let iv = window(&f.d, &f.n, a, b, regime);
    let mut st = RegStat { nint: iv.len(), ..Default::default() };
    let mut surv = Vec::new();
    let half = if off2 {
        let h = e / f.w[0] as i128;
        assert!(h * f.w[0] as i128 == e);
        h
    } else {
        0
    };
    for &(lo, hi) in &iv {
        let (ylo, yhi) = (lo - half - k as i128, hi - half);
        let mut masks: Vec<u64> = Vec::new();
        st.work += find(&vals, k, ylo, yhi, &mut |m| masks.push(m));
        for m in masks {
            st.cand += 1;
            let (dp, inw, sv) = test(f, m, a, b, regime, off2);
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

// families: exact enumeration of the 59-sets W of primes <= 3000 with S(W) > 2 - eps, eps = 1/ea + 1/eb (or 0)
pub fn families(ea: u64, eb: u64) -> Vec<Vec<u64>> {
    let pr = primes_upto(3000);
    let e: u128 = 1u128 << KB;
    let up: Vec<u128> = pr.iter().map(|&p| (e + p as u128 - 1) / p as u128).collect();
    let mut ps = vec![0u128; pr.len() + 1];
    for i in 0..pr.len() {
        ps[i + 1] = ps[i] + up[i];
    }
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

pub fn t3(w: &[u64]) -> usize {
    w.iter().filter(|&&p| p % 4 == 3).count() % 4
}

pub fn load_families(path: &str) -> Vec<(usize, Vec<u64>)> {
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

// exact predicate x(S-x) < 1 <= g(x) from the definitions (famx exact_pred, generalised)
pub fn exact_pred(w: &[u64], mask: u64, a: u64, b: u64, regime: u8, off2: bool) -> bool {
    let mut sel = vec![];
    let mut oth = vec![];
    if off2 {
        sel.push(w[0]);
    } else {
        oth.push(w[0]);
    }
    for i in 1..w.len() {
        if mask >> (i - 1) & 1 == 1 {
            sel.push(w[i]);
        } else {
            oth.push(w[i]);
        }
    }
    let (g, gp) = dn(&sel);
    let (h, hp) = dn(&oth);
    let f_lt1 = &gp * &hp < &g * &h;
    let g_ge1 = if regime == 0 { (&gp * a + &g) * (&hp * b + &h) >= &g * &h * a * b } else { (&gp * a * b + &g * (a + b)) * &hp >= &g * &h * a * b };
    f_lt1 && g_ge1
}

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        mix(self.0)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}
