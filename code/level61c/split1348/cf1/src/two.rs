// two.rs (split1348): the two-large-primes case, per-family window search (famx regimes, generalised in fam.rs).
use crate::fam::*;
use num_integer::Integer;
use num_bigint::BigInt;
use std::time::Instant;
use std::collections::HashSet;

pub fn inv_mod(a: u64, m: u64) -> Option<u64> {
    let (mut r0, mut r1) = (m as i128, (a % m) as i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        let r2 = r0 - q * r1;
        r0 = r1;
        r1 = r2;
        let t2 = t0 - q * t1;
        t0 = t1;
        t1 = t2;
    }
    if r0 != 1 {
        return None;
    }
    Some((((t0 % m as i128) + m as i128) % m as i128) as u64)
}

// tail-free cascade for 13+48, case C2 (u in P): F0 = {2} u {odd w[i+1] : bit i}, Q = W \ F0 (2 not in Q).
// For odd p in F0: sigma(Q) = p (mod p^2), sigma(Q) mod p^2 = sum_{odd w in W, w != p} w^-1 - sum_{odd f in F0, f != p} f^-1.
pub struct CTab2 {
    pub p: Vec<u64>,
    pub m: Vec<u64>,
    pub sw: Vec<u64>,
    pub inv: Vec<Vec<u64>>,
    pub minv: Vec<Vec<u64>>, // minv[i][j] = (p_i^2)^-1 mod p_j^2 (i != j)
}
impl CTab2 {
    pub fn new(w: &[u64]) -> CTab2 {
        assert!(w[0] == 2);
        let n = w.len() - 1;
        let (mut p, mut m, mut sw, mut inv) = (vec![], vec![], vec![], vec![]);
        for i in 0..n {
            let pi = w[i + 1];
            let mm = pi * pi;
            let row: Vec<u64> = (0..n).map(|j| if j == i { 0 } else { inv_mod(w[j + 1] % mm, mm).unwrap() }).collect();
            let mut s = 0u64;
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
        let minv: Vec<Vec<u64>> = (0..n).map(|i| (0..n).map(|j| if i == j { 0 } else { inv_mod(m[i] % m[j], m[j]).unwrap() }).collect()).collect();
        CTab2 { p, m, sw, inv, minv }
    }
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

// ===================================================================================================================
// Two large primes: U = W u {u, z}, W = 59 primes <= 3000 (all primes <= 167, 20 primes of (167, 3000]), u > 3000,
// z = max P >= ZB = 10^19 (bounds2.gp).  S(U) > 2, so S(W) > 2 - 1/u - 1/z.
//   Part CF  (3000 < u <= U1, u on either side): the one-prime engine (do_family) on W' = W u {u}, z the only prime
//            outside W' (the convergent identity holds for any U = W' u {z}, z in P).  Law mod 4: t_W + [u = 3 mod 4]
//            in {1, 2} mod 4 (prop:onemodfour: the primes = 3 mod 4 in U number 2 mod 4; z's class is free).
//   Part L   (u > U1): per family (S(W) > 2 - 1/U1 - 1/ZB, t_W != 3 mod 4), two window searches (fam.rs):
//            C1 (u in Q): A = P \ {z} = {2} + 11 odd primes of W, regime (ii) with (a, b) = (ZB, U1);
//               every candidate: (a) if E x lies in the window for u > 2^60 [(ii) with (ZB, 2^60), fixed point,
//               widened] -> exact int_ii; (b) u-CRT for u <= 2^60: for odd p in A, sigma(Q) = p (mod p^2) with
//               Q = (W \ A) u {u} gives 1/u = p - sigma(W \ A) (mod p^2); if that is 0 mod p: killed; else
//               u = r_p (mod p^2) for every odd p in A, and prod p^2 >= (3*5*...*37)^2 > 2^83, so u <= 2^60
//               forces u = u* (Garner over the largest p until the modulus exceeds 2^61); kill unless u* <= 2^60
//               and u* = r_p for all p; a pass -> exact int_ii.
//            C2 (u in P): F0 = P \ {u, z} = {2} + 10 odd primes, regime (iii) with (a, b) = (U1, ZB); Q = W \ F0 has
//               no tail: cascade sigma(Q) = p (mod p^2) at every odd p in F0 (CTab2), then exact int_iii.
pub const ZB: u64 = 10_000_000_000_000_000_000;
pub const U1: u64 = 2_000_000;
const T60: u64 = 1 << 60;

pub struct Fam2 {
    pub w: Vec<u64>,
    pub s2: f64, // S(W) - 2 (f64, display/prefilter only)
    pub t3: usize,
}

// exact enumeration: 59-sets W = (primes <= 167) u X, |X| = 20, with S(W) > 2 - 1/3001 - 1/ZB; sorted by S descending
pub fn families2() -> Vec<Fam2> {
    use num_bigint::BigUint;
    use num_traits::ToPrimitive;
    let pr = primes_upto(3000);
    let small: Vec<u64> = pr.iter().cloned().filter(|&p| p <= 167).collect();
    let pool: Vec<u64> = pr.iter().cloned().filter(|&p| p > 167).collect();
    let e: u128 = 1u128 << KB;
    let up: Vec<u128> = pool.iter().map(|&p| (e + p as u128 - 1) / p as u128).collect();
    let mut ps = vec![0u128; pool.len() + 1];
    for i in 0..pool.len() {
        ps[i + 1] = ps[i] + up[i];
    }
    let (d0, n0) = crate::dn(&small);
    // threshold for sigma(X): 2 - T167 - 1/3001 - 1/ZB = num/den
    let den = BigInt::from(d0.clone()) * 3001u64 * ZB;
    let num = (BigInt::from(d0.clone()) * 2 - BigInt::from(n0.clone())) * 3001u64 * ZB - BigInt::from(d0.clone()) * ZB - BigInt::from(d0.clone()) * 3001u64;
    let numb: BigInt = num * BigInt::from(e);
    let tlo = numb.div_floor(&den).to_u128().unwrap();
    let mut out = Vec::new();
    let mut cur: Vec<usize> = Vec::new();
    fn rec(pool: &[u64], up: &[u128], ps: &[u128], i: usize, left: usize, s: u128, tlo: u128, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if left == 0 {
            out.push(cur.clone());
            return;
        }
        let mut j = i;
        while j + left <= pool.len() {
            if s + ps[j + left] - ps[j] <= tlo {
                break;
            }
            cur.push(j);
            rec(pool, up, ps, j + 1, left - 1, s + up[j], tlo, cur, out);
            cur.pop();
            j += 1;
        }
    }
    let mut leaves = Vec::new();
    rec(&pool, &up, &ps, 0, 20, 0, tlo, &mut cur, &mut leaves);
    for l in leaves {
        let mut w = small.clone();
        w.extend(l.iter().map(|&j| pool[j]));
        let (d, n): (BigUint, BigUint) = crate::dn(&w);
        // exact: S(W) > 2 - 1/3001 - 1/ZB  <=>  n 3001 ZB > d (2 * 3001 ZB - ZB - 3001)
        let lhs = &n * 3001u64 * ZB;
        let rhs = &d * (BigUint::from(2u64 * 3001) * ZB - ZB - 3001u64);
        if lhs <= rhs {
            continue;
        }
        let s2 = if n >= &d * 2u32 { crate::big_ratio(&(&n - &d * 2u32), &d) } else { -crate::big_ratio(&(&d * 2u32 - &n), &d) };
        let t3 = w.iter().filter(|&&p| p % 4 == 3).count() % 4;
        out.push(Fam2 { w, s2, t3 });
    }
    out.sort_by(|a, b| b.s2.partial_cmp(&a.s2).unwrap());
    out
}

pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

// ---------------------------------------------------------------- Part CF: u in [ulo, uhi)
pub fn part_cf(fams: &[Fam2], ulo: u64, uhi: u64) -> (crate::Stat, Vec<String>, u64, u64) {
    use num_bigint::BigUint;
    let ctx = crate::Ctx { z1: BigUint::from(ZB), weak_all: false, single: std::env::var("TWOROOT").is_err(), exact_ref: std::env::var("EXACTREF").is_ok() };
    let mut st = crate::Stat::new();
    let mut sv = Vec::new();
    let (mut npairs, mut nu) = (0u64, 0u64);
    let zb = BigUint::from(ZB);
    for u in ulo..uhi {
        if u <= 3000 || !is_prime(u) {
            continue;
        }
        nu += 1;
        let cu = (u % 4 == 3) as usize;
        for f in fams {
            // f64 prefilter (S sorted descending; error < 1e-15 against the margin 1e-12)
            if f.s2 + 1.0 / (u as f64) < -1e-12 {
                break;
            }
            let t = (f.t3 + cu) % 4;
            if t == 0 || t == 3 {
                continue;
            }
            let mut w = f.w.clone();
            w.push(u);
            w.sort();
            let (d, n) = crate::dn(&w);
            // exact: S(W') > 2 - 1/ZB  <=>  n ZB > d (2 ZB - 1)
            if &n * &zb <= &d * (&zb * 2u32 - 1u32) {
                continue;
            }
            npairs += 1;
            crate::do_family(&w, &d, &n, &ctx, &mut st, &mut sv);
        }
        if std::path::Path::new("STOP").exists() {
            return (st, sv, npairs, u64::MAX);
        }
    }
    (st, sv, npairs, nu)
}

// ---------------------------------------------------------------- Part L: one family, C1 and C2
#[derive(Default, Clone)]
pub struct LStat {
    pub fam: u64,
    pub c1_nint: u64,
    pub c1_cand: u64,
    pub c1_work: u64,
    pub c1_narrow: u64,
    pub c1_kill0: u64,
    pub c1_garner: u64,
    pub c1_pass: u64,
    pub c1_exact: u64,
    pub c1_dpos: u64,
    pub c2_cand: u64,
    pub c2_work: u64,
    pub c2_casc: u64,
    pub surv: u64,
    pub hash: u64,
}
impl LStat {
    pub fn add(&mut self, o: &LStat) {
        self.fam += o.fam;
        self.c1_nint += o.c1_nint;
        self.c1_cand += o.c1_cand;
        self.c1_work += o.c1_work;
        self.c1_narrow += o.c1_narrow;
        self.c1_kill0 += o.c1_kill0;
        self.c1_garner += o.c1_garner;
        self.c1_pass += o.c1_pass;
        self.c1_exact += o.c1_exact;
        self.c1_dpos += o.c1_dpos;
        self.c2_cand += o.c2_cand;
        self.c2_work += o.c2_work;
        self.c2_casc += o.c2_casc;
        self.surv += o.surv;
        self.hash = self.hash.wrapping_add(o.hash);
    }
    pub fn line(&self) -> String {
        format!(
            "fam={} C1: nint={} cand={} work={} narrow={} kill0={} garner_big={} pass={} exact={} dpos={} C2: cand={} work={} casc={} surv={} h={:016x}",
            self.fam, self.c1_nint, self.c1_cand, self.c1_work, self.c1_narrow, self.c1_kill0, self.c1_garner, self.c1_pass, self.c1_exact, self.c1_dpos,
            self.c2_cand, self.c2_work, self.c2_casc, self.surv, self.hash
        )
    }
}

// u-CRT decision for one C1 candidate: returns 0 = killed (some 1/u = 0 mod p), 1 = killed (u* > 2^60 or a residue
// differs), 2 = pass (u* <= 2^60 matches every residue).  Also returns u* (for tests).
pub fn ucrt(ct: &CTab2, mask: u64) -> (u8, u128) {
    // residues r_p = (p - sigma(W \ A))^-1 mod p^2 for the odd p of A, largest p first
    let mut res: [(u64, u64); 12] = [(0, 0); 12];
    let mut nr = 0;
    let mut x = mask;
    while x != 0 {
        let i = 63 - x.leading_zeros() as usize;
        x &= !(1u64 << i);
        let p = ct.p[i];
        let mm = ct.m[i];
        let sq = ct.resid(mask, i); // sigma(W \ A) mod p^2 (W \ A has no 2: 2 is in A)
        let t = (p + mm - sq) % mm;
        if t % p == 0 {
            return (0, 0);
        }
        res[nr] = (mm, inv_mod(t, mm).unwrap());
        nr += 1;
    }
    // Garner: u* = r_0 mod m_0, then lift until the modulus exceeds 2^61
    let (mut ustar, mut modu): (u128, u128) = (res[0].1 as u128, res[0].0 as u128);
    let mut k = 1;
    while modu <= (1u128 << 61) && k < nr {
        let (mm, r) = res[k];
        // u* + modu * c = r (mod mm), c = (r - u*) * modu^-1 mod mm
        let um = (ustar % mm as u128) as u64;
        let mi = inv_mod((modu % mm as u128) as u64, mm).unwrap();
        let c = (((r + mm - um) % mm) as u128 * mi as u128 % mm as u128) as u128;
        ustar += modu * c;
        modu *= mm as u128;
        k += 1;
    }
    assert!(modu > (1u128 << 61), "u-CRT modulus too small");
    if ustar > T60 as u128 {
        return (1, ustar);
    }
    for j in k..nr {
        let (mm, r) = res[j];
        if (ustar % mm as u128) as u64 != r {
            return (1, ustar);
        }
    }
    (2, ustar)
}

// fast u-CRT (production): residues computed lazily, largest p first; stops as soon as the candidate is killed.
// Decision (pass / kill) identical to ucrt (checked by the mode ucrtcmp): pass <=> no t_p = 0 mod p, and the CRT
// solution u* mod prod p^2 (> 2^83) is <= 2^60.  Returns true for pass.
#[inline]
#[inline]
fn inv64(a: u64, m: u64) -> u64 {
    // a^-1 mod m for m < 2^32, gcd(a, m) = 1 (callers guarantee it); i64 extended Euclid
    let (mut r0, mut r1) = (m as i64, (a % m) as i64);
    let (mut t0, mut t1) = (0i64, 1i64);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    debug_assert!(r0 == 1);
    if r0 != 1 {
        panic!("inv64: not invertible");
    }
    (if t0 < 0 { t0 + m as i64 } else { t0 }) as u64
}

pub fn ucrt_fast(ct: &CTab2, mask: u64) -> bool {
    let mut x = mask;
    let (mut ustar, mut modu): (u128, u128) = (0, 1);
    while x != 0 {
        let i = 63 - x.leading_zeros() as usize;
        x &= !(1u64 << i);
        let p = ct.p[i];
        let mm = ct.m[i];
        let sq = ct.resid(mask, i);
        let t = (p + mm - sq) % mm;
        if t % p == 0 {
            return false;
        }
        let r = inv64(t, mm);
        if modu > (1u128 << 61) {
            // u* fixed (<= 2^60): must match
            if (ustar % mm as u128) as u64 != r {
                return false;
            }
        } else {
            let um = (ustar % mm as u128) as u64;
            let mi = inv64((modu % mm as u128) as u64, mm);
            let c = ((r + mm - um) % mm) as u128 * mi as u128 % mm as u128;
            ustar += modu * c;
            modu *= mm as u128;
            if modu > (1u128 << 61) && ustar > T60 as u128 {
                return false;
            }
        }
    }
    assert!(modu > (1u128 << 61), "u-CRT modulus too small");
    true
}

// u-CRT, version 2 (production).  Same decision as ucrt / ucrt_fast (mode ucrtcmp):
//   pass <=> t_p != 0 mod p for every odd p in A, and u* = CRT(t_p^-1 mod p^2) satisfies u* <= 2^60.
// (1) t_p for all odd p in A and the test t_p = 0 mod p (no inversion); (2) Garner in mixed radix, largest p first,
// with the table minv (inverses of p_i^2 mod p_j^2), all in u64 (moduli < 2^24); u* assembled in u128 once the
// modulus exceeds 2^61; the remaining residues compared.
#[inline]
pub fn ucrt2(ct: &CTab2, mask: u64) -> bool {
    let mut idx = [0usize; 16];
    let mut tt = [0u64; 16];
    let mut nr = 0;
    let mut x = mask;
    while x != 0 {
        let i = 63 - x.leading_zeros() as usize;
        x &= !(1u64 << i);
        let p = ct.p[i];
        let mm = ct.m[i];
        let t = (p + mm - ct.resid(mask, i)) % mm;
        if t % p == 0 {
            return false;
        }
        idx[nr] = i;
        tt[nr] = t;
        nr += 1;
    }
    // mixed radix digits c_k: u* = c_0 + m_0 (c_1 + m_1 (c_2 + ...))
    let mut c = [0u64; 16];
    let mut modu: u128 = 1;
    let mut k = 0;
    while k < nr && modu <= (1u128 << 61) {
        let i = idx[k];
        let mm = ct.m[i];
        let r = inv64(tt[k], mm);
        // value of the partial u* mod mm: Horner over the digits
        let mut v = 0u64;
        for l in (0..k).rev() {
            v = (v * (ct.m[idx[l]] % mm) + c[l]) % mm;
        }
        // c_k = (r - v) * (m_0 ... m_{k-1})^-1 mod mm
        let mut iv = 1u64;
        for l in 0..k {
            iv = iv * ct.minv[idx[l]][i] % mm;
        }
        c[k] = (r + mm - v) % mm * iv % mm;
        modu *= mm as u128;
        k += 1;
    }
    assert!(modu > (1u128 << 61), "u-CRT modulus too small");
    let mut us: u128 = 0;
    for l in (0..k).rev() {
        us = us * ct.m[idx[l]] as u128 + c[l] as u128;
    }
    if us > T60 as u128 {
        return false;
    }
    let u = us as u64;
    for l in k..nr {
        let mm = ct.m[idx[l]];
        // u t = 1 mod mm
        if (u % mm) as u128 * tt[l] as u128 % mm as u128 != 1 {
            return false;
        }
    }
    true
}

// find with a bucket index on the stored list (production).  Same callback multiset and work count as fam::find
// (mode findcmp).
pub fn find_fast(vals: &[i128], k: usize, lo: i128, hi: i128, cb: &mut dyn FnMut(u64)) -> u64 {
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
        let keys: Vec<i128> = list.iter().map(|e| e.0).collect();
        let gms: Vec<u64> = list.iter().map(|&(_, m)| glob(m, mi)).collect();
        let len = keys.len();
        let kmin = keys[0];
        let span = (keys[len - 1] - kmin) as u128 + 1;
        let nb: usize = (len.next_power_of_two()).clamp(1, 1 << 22);
        let mut sh = 0u32;
        while (span >> sh) > nb as u128 {
            sh += 1;
        }
        // start[b] = first index whose key has bucket >= b
        let mut start = vec![len; nb + 2];
        {
            let mut j = 0usize;
            for b in 0..=nb + 1 {
                while j < len && (((keys[j] - kmin) as u128) >> sh) < b as u128 {
                    j += 1;
                }
                start[b] = j;
            }
        }
        subs(sv, sp, 0, sc, 0, 0, lo - maxs(mp, mc), hi - mins(mp, mc), &mut |v, m| {
            work += 1;
            let lw = lo - v;
            let up = hi - v;
            let mut j = if lw <= kmin {
                0
            } else {
                let b = ((lw - kmin) as u128) >> sh;
                if b > nb as u128 { len } else { start[b as usize] }
            };
            while j < len && keys[j] < lw {
                j += 1;
            }
            if j < len && keys[j] <= up {
                let gm = glob(m, si);
                while j < len && keys[j] <= up {
                    cb(gms[j] | gm);
                    j += 1;
                }
            }
        });
    }
    work
}

pub fn part_l_family(w: &[u64], sv: &mut Vec<String>) -> LStat {
    let f = Fam::new(w.to_vec());
    let mut st = LStat { fam: 1, ..Default::default() };
    let e: i128 = 1i128 << KB;
    let half = e / 2;
    let vals: Vec<i128> = f.w[1..].iter().map(|&p| e / p as i128).collect();
    let ct = CTab2::new(&f.w);
    // ---- C1
    let iv = window(&f.d, &f.n, ZB, U1, 0);
    let ivn = window(&f.d, &f.n, ZB, T60, 0); // u > 2^60 window (a subset of iv), fixed point
    st.c1_nint = iv.len() as u64;
    let skipu = std::env::var("SKIPU").is_ok();
    for &(lo, hi) in &iv {
        let mut exact: Vec<u64> = Vec::new();
        st.c1_work += find_fast(&vals, 11, lo - half - 11, hi - half, &mut |m| {
            st.c1_cand += 1;
            st.hash = st.hash.wrapping_add(mix(m));
            // narrow window membership (fixed point sum within [sum, sum + 11), widened)
            let mut s = 0i128;
            let mut y = m;
            while y != 0 {
                let j = y.trailing_zeros() as usize;
                s += vals[j];
                y &= y - 1;
            }
            let xs = s + half;
            if ivn.iter().any(|&(l, h)| xs + 11 >= l && xs <= h) {
                st.c1_narrow += 1;
                exact.push(m);
            }
            if skipu { st.c1_garner += 1; return; }
            if ucrt2(&ct, m) {
                st.c1_pass += 1;
                exact.push(m);
            } else {
                st.c1_garner += 1;
            }
        });
        exact.sort();
        exact.dedup();
        for m in exact {
            st.c1_exact += 1;
            let (dp, _inw, s) = test(&f, m, ZB, U1, 0, true);
            if dp {
                st.c1_dpos += 1;
            }
            if let Some(s) = s {
                st.surv += 1;
                sv.push(s);
            }
        }
    }
    // ---- C2
    let iv2 = window(&f.d, &f.n, U1, ZB, 1);
    for &(lo, hi) in &iv2 {
        let mut pass: Vec<u64> = Vec::new();
        st.c2_work += find_fast(&vals, 10, lo - half - 10, hi - half, &mut |m| {
            st.c2_cand += 1;
            st.hash = st.hash.wrapping_add(mix(m ^ (1u64 << 63)));
            if ct.cascade(m) {
                pass.push(m);
            }
        });
        for m in pass {
            st.c2_casc += 1;
            let (_dp, _inw, s) = test(&f, m, U1, ZB, 1, true);
            if let Some(s) = s {
                st.surv += 1;
                sv.push(s);
            }
        }
    }
    st
}

// independent floating-point listing (copied from split1249/s1249 xcheck_regime): (candidates, in window, hash)
pub fn xcheck_regime(f: &Fam, a: u64, b: u64, regime: u8, k: usize, off2: bool) -> (u64, u64, u64) {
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
