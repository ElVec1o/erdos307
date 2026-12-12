// casea.rs (split1249): case A of the split 12+49 at level 61 by the z-CRT.
//
// Case A: z = max P is the only prime of U above 3000, or the other one, u, is in Q with u <= 2^30.
// P = A u {z}, A = A_in u X, A_in = odd primes <= 167 of P (2 is in Q by parity), X = primes of P in (167,3000],
// j = |X|, |A_in| = 11 - j.  Q0 = (primes <= 167) \ A_in (all primes <= 167 are in U, cor:l61n167), |Q0| = 28 + j,
// I = primes of Q in (167,3000], |I| = 21 - j - [u].
// Local two-cycle condition: for q in Q, sigma(P) = q (mod q^2) (q-adically).  For q in Q0: 1/z = q - sigma(A) mod q^2,
// so w_q = q - sigma(A) must be a unit mod q (else: no z, the item is rejected exactly) and z = 1/w_q mod q^2; by CRT
// z = z0 mod M = D(Q0)^2.  From N(P) = D(Q): z = (D(Q) - D(A))/N(A) < D(Q0) D(I) u / N(A), and
// ln(z/M) < lnDIu_j - theta(167) - ln D(X) - ln sigma(A), lnDIu_j a Lagrangian (LP-dual) bound on ln(D(I) u) under the
// mass condition.  When that is < 0 (asserted per item: "only one candidate z"), z = z0, and z0 <= zmax is tested on
// frac(z0/M) = sum_q (v_q / q^2) mod 1 in 64-bit fixed point (each term rounded down: true value in [acc, acc+39) ulps).
// Items passing go to the exact test (bigint CRT, congruences re-checked, D(Q) factored, N(Q) = D(A) z0).
use crate::fam::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};

pub const EA: u32 = 62;
pub const NS: usize = 39; // primes <= 167
pub const KCHK_EVERY: u64 = 1 << 13;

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

fn fx_floor(n: &BigInt, d: &BigInt) -> i128 {
    fdiv(&(n << EA), d).to_i128().unwrap()
}
fn fx_ceil(n: &BigInt, d: &BigInt) -> i128 {
    cdiv(&(n << EA), d).to_i128().unwrap()
}

pub fn isqrt_u128(x: u128) -> u128 {
    if x == 0 {
        return 0;
    }
    let mut r = (x as f64).sqrt() as u128;
    while r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

// Lagrangian bound: max { sum_{p in I} ln p : I subset pool, |I| = m, sigma(I) >= l } <= min_lam>=0 [top_m(ln p + lam/p) - lam l]
pub fn lagr(pool: &[u64], m: usize, l: f64) -> (f64, f64) {
    let f = |lam: f64| -> f64 {
        let mut v: Vec<f64> = pool.iter().map(|&p| (p as f64).ln() + lam / p as f64).collect();
        v.sort_by(|a, b| b.partial_cmp(a).unwrap());
        v[..m].iter().sum::<f64>() - lam * l
    };
    let (mut a, mut b) = (0.0f64, 1.0e7f64);
    let g = 0.6180339887498949f64;
    for _ in 0..300 {
        let c = b - g * (b - a);
        let d = a + g * (b - a);
        if f(c) <= f(d) {
            b = d;
        } else {
            a = c;
        }
    }
    let lam = 0.5 * (a + b);
    let (v0, v1) = (f(0.0), f(lam));
    if v0 <= v1 {
        (v0, 0.0)
    } else {
        (v1, lam)
    }
}

pub struct ACtx {
    pub zb: u64,
    pub small: Vec<u64>,
    pub pool: Vec<u64>,
    pub m2: Vec<u64>,
    pub invt: Vec<Vec<u32>>,
    pub pinv: Vec<Vec<u32>>,
    pub sinv: Vec<Vec<u32>>,
    pub fpt: Vec<Vec<u64>>,
    pub fls: Vec<i128>,
    pub flp: Vec<i128>,
    pub prep: Vec<i128>,
    pub lnp: Vec<f64>,
    pub theta167: f64,
    pub t167_lo: i128,
    pub t167_hi: i128,
    pub e0_lo: i128,
    pub top_hi: Vec<i128>,
    pub zinv_hi: i128,
    pub r1_lo: i128,
    pub r2_hi: i128,
    pub lndiu: Vec<f64>,
    pub info: Vec<String>,
}

pub struct ASetup {
    pub j: usize,
    pub ain: Vec<usize>,
    pub q0: Vec<usize>,
    pub beta: [u64; NS],
    pub cq: [u64; NS],
    pub s_lo: i128,
    pub xlo: i128,
    pub xhi: i128,
}

#[derive(Default, Clone, Debug)]
pub struct AStat {
    pub nain: u64,
    pub items: u64,
    pub rej: u64,
    pub pass: u64,
    pub exact: [u64; 6],
    pub surv: u64,
    pub jfail: u64,
    pub minmarg: f64,
    pub kchk: u64,
    pub hash: u64,
}

impl ACtx {
    pub fn new(zb: u64) -> ACtx {
        let pr = primes_upto(3000);
        let small: Vec<u64> = pr[..NS].to_vec();
        assert!(small[NS - 1] == 167 && pr[NS] == 173);
        let pool: Vec<u64> = pr[NS..].to_vec();
        let m2: Vec<u64> = small.iter().map(|&q| q * q).collect();
        let invt: Vec<Vec<u32>> = m2.iter().map(|&m| (0..m).map(|w| inv_mod(w, m).map_or(u32::MAX, |v| v as u32)).collect()).collect();
        let pinv: Vec<Vec<u32>> = m2.iter().map(|&m| pool.iter().map(|&x| inv_mod(x % m, m).unwrap() as u32).collect()).collect();
        let sinv: Vec<Vec<u32>> = m2.iter().map(|&m| small.iter().map(|&p| inv_mod(p % m, m).map_or(u32::MAX, |v| v as u32)).collect()).collect();
        let fpt: Vec<Vec<u64>> = m2.iter().map(|&m| (0..m).map(|v| (((v as u128) << 64) / m as u128) as u64).collect()).collect();
        let e: i128 = 1i128 << EA;
        let fls: Vec<i128> = small.iter().map(|&p| e / p as i128).collect();
        let flp: Vec<i128> = pool.iter().map(|&p| e / p as i128).collect();
        let mut prep = vec![0i128; flp.len() + 1];
        for i in 0..flp.len() {
            prep[i + 1] = prep[i] + flp[i];
        }
        let lnp: Vec<f64> = pool.iter().map(|&p| (p as f64).ln()).collect();
        let theta167: f64 = small.iter().map(|&p| (p as f64).ln()).sum();
        let (d167, n167) = dn(&small);
        let t167_lo = fx_floor(&n167, &d167);
        let t167_hi = fx_ceil(&n167, &d167);
        let e0_lo = fx_floor(&(&d167 * 2 - &n167), &d167);
        let top_hi: Vec<i128> = (0..=22).map(|m| {
            let (d, n) = dn(&pool[..m]);
            fx_ceil(&n, &d)
        }).collect();
        let zinv_hi = fx_ceil(&BigInt::one(), &BigInt::from(zb));
        let s_hi = (t167_hi + top_hi[21] + zinv_hi) as u128;
        let e2: u128 = 1u128 << (2 * EA);
        let disc = s_hi * s_hi - 4 * e2;
        let sq_hi = isqrt_u128(disc) + 1;
        let r1_lo = ((s_hi - sq_hi) / 2) as i128;
        let r2_hi = ((s_hi + sq_hi + 1) / 2) as i128;
        let mut info = vec![];
        let ef = e as f64;
        info.push(format!(
            "ACONST zb={} T167=[{},{}] e0_lo={} top21_hi={} Smax_hi={} r1_lo={:.12} r2_hi={:.12} theta167={:.12}",
            zb, t167_lo, t167_hi, e0_lo, top_hi[21], s_hi, r1_lo as f64 / ef, r2_hi as f64 / ef, theta167
        ));
        // lnDIu_j: bound on ln(D(I) [u]) given j: no u: |I| = 21-j, sigma(I) >= L_j; u: |I| = 20-j, sigma(I) >= L_j - 1/3001, u <= 2^30
        let mut lndiu = vec![];
        for j in 0..=11usize {
            let lj = (e0_lo - top_hi[j] - zinv_hi) as f64 / ef - 1e-15;
            let (b1, l1) = lagr(&pool, 21 - j, lj);
            let (b2, l2) = lagr(&pool, 20 - j, lj - 1.0 / 3001.0 - 1e-15);
            let b2u = b2 + 30.0 * 2f64.ln();
            let b = b1.max(b2u) + 1e-6;
            info.push(format!("LAGR j={} L={:.17e} m1={} lam1={:.17e} b1={:.12} m2={} lam2={:.17e} b2={:.12} b2+30ln2={:.12} lnDIu={:.12}", j, lj, 21 - j, l1, b1, 20 - j, l2, b2, b2u, b));
            lndiu.push(b);
        }
        ACtx { zb, small, pool, m2, invt, pinv, sinv, fpt, fls, flp, prep, lnp, theta167, t167_lo, t167_hi, e0_lo, top_hi, zinv_hi, r1_lo, r2_hi, lndiu, info }
    }

    // all A_in (bitmask over small indices 1..38) for a given j, in lexicographic DFS order
    pub fn ain_list(&self, j: usize) -> Vec<u64> {
        let c = 11 - j;
        let slo = self.r1_lo - self.top_hi[j] - self.zinv_hi;
        let shi = self.r2_hi;
        let vals: Vec<i128> = self.fls[1..].to_vec();
        let mut pre = vec![0i128; vals.len() + 1];
        for i in 0..vals.len() {
            pre[i + 1] = pre[i] + vals[i];
        }
        let mut out = vec![];
        if c == 0 {
            if 0 >= slo - c as i128 && 0 <= shi {
                out.push(0);
            }
            return out;
        }
        subs(&vals, &pre, 0, c, 0, 0, slo - c as i128, shi, &mut |_s, m| out.push(m << 1));
        out
    }

    pub fn setup(&self, j: usize, mask: u64) -> ASetup {
        let e2: i128 = 1i128 << (2 * EA);
        let ain: Vec<usize> = (1..NS).filter(|&i| mask >> i & 1 == 1).collect();
        assert!(ain.len() == 11 - j && mask & 1 == 0);
        let q0: Vec<usize> = (0..NS).filter(|&i| mask >> i & 1 == 0).collect();
        let s_lo: i128 = ain.iter().map(|&i| self.fls[i]).sum();
        let s_hi = s_lo + ain.len() as i128;
        let m = 21 - j;
        let h_hi = -((-e2).div_floor(&(self.t167_lo - s_hi))) - s_lo; // ceil(E^2/(T_lo - s_hi)) - s_lo
        let l1 = e2.div_floor(&(self.t167_hi - s_lo + self.top_hi[m])) - s_hi - self.zinv_hi;
        let l3 = self.e0_lo - self.top_hi[m] - self.zinv_hi;
        let l = l1.max(l3);
        let mut beta = [0u64; NS];
        let mut cq = [0u64; NS];
        for &q in &q0 {
            let mm = self.m2[q];
            let mut s = 0u64;
            for &p in &ain {
                s = (s + self.sinv[q][p] as u64) % mm;
            }
            beta[q] = (self.small[q] % mm + mm - s) % mm;
            let mut pm = 1u64;
            for &q2 in &q0 {
                if q2 != q {
                    pm = pm * (self.m2[q2] % mm) % mm;
                }
            }
            cq[q] = inv_mod(pm, mm).unwrap();
        }
        ASetup { j, ain, q0, beta, cq, s_lo, xlo: l - j as i128, xhi: h_hi }
    }

    // enumerate X for a setup; cb(x indices, xs_lo = sum floor, lnx)
    pub fn xenum(&self, st: &ASetup, cb: &mut dyn FnMut(&[usize], i128, f64)) {
        if st.j == 0 {
            if 0 >= st.xlo && 0 <= st.xhi {
                cb(&[], 0, 0.0);
            }
            return;
        }
        let mut cur: Vec<usize> = Vec::with_capacity(st.j);
        self.xdfs(0, st.j, 0, 0.0, st.xlo, st.xhi, &mut cur, cb);
    }

    fn xdfs(&self, i: usize, left: usize, s: i128, lnx: f64, lo: i128, hi: i128, cur: &mut Vec<usize>, cb: &mut dyn FnMut(&[usize], i128, f64)) {
        if left == 0 {
            if s >= lo && s <= hi {
                cb(cur, s, lnx);
            }
            return;
        }
        let n = self.flp.len();
        let tail = self.prep[n] - self.prep[n - (left - 1)];
        let mut t = i;
        while t + left <= n {
            if s + self.prep[t + left] - self.prep[t] < lo {
                break;
            }
            if s + self.flp[t] + tail <= hi {
                cur.push(t);
                self.xdfs(t + 1, left - 1, s + self.flp[t], lnx + self.lnp[t], lo, hi, cur, cb);
                cur.pop();
            }
            t += 1;
        }
    }

    // the kernel: Some(acc) or None (some w_q = 0 mod q: no z at all)
    #[inline]
    pub fn kernel(&self, st: &ASetup, x: &[usize]) -> Option<u64> {
        let mut acc: u64 = 0;
        let jj = x.len() as u64;
        for &q in &st.q0 {
            let m = self.m2[q];
            let pq = &self.pinv[q];
            let mut w = st.beta[q] + jj * m;
            for &xi in x {
                w -= pq[xi] as u64;
            }
            let w = w % m;
            if w % self.small[q] == 0 {
                return None;
            }
            let r = self.invt[q][w as usize] as u64;
            let v = r * st.cq[q] % m;
            acc = acc.wrapping_add(self.fpt[q][v as usize]);
        }
        Some(acc)
    }

    // ln(zmax/M) upper bound for the item
    #[inline]
    pub fn lnratio(&self, st: &ASetup, xs_lo: i128, lnx: f64) -> f64 {
        let sa = (st.s_lo + xs_lo) as f64 / (1i128 << EA) as f64; // <= sigma(A)
        self.lndiu[st.j] - self.theta167 - lnx - sa.ln() + 1e-6
    }

    #[inline]
    pub fn threshold(ex: f64) -> u64 {
        assert!(ex < 0.0);
        (ex.exp() * 18446744073709551616.0) as u64 + 64
    }

    #[inline]
    pub fn passes(acc: u64, thr: u64) -> bool {
        acc <= thr || acc >= u64::MAX - 63
    }

    // exact z0 by CRT from the item; checks consistency with acc and the congruences (panics on a mismatch)
    pub fn crt_exact(&self, st: &ASetup, x: &[usize], acc: u64) -> (BigInt, BigInt) {
        let mut mm = BigInt::one();
        for &q in &st.q0 {
            mm *= self.m2[q];
        }
        let mut z0 = BigInt::zero();
        for &q in &st.q0 {
            let m = self.m2[q];
            let mut w = st.beta[q] + x.len() as u64 * m;
            for &xi in x {
                w -= self.pinv[q][xi] as u64;
            }
            let w = w % m;
            let r = inv_mod(w, m).expect("unit");
            let v = r * st.cq[q] % m;
            z0 += (&mm / m) * v;
        }
        z0 = z0.mod_floor(&mm);
        let fz: BigInt = (&z0 << 64) / &mm;
        let fz = fz.to_u64().unwrap();
        let d = fz.wrapping_sub(acc);
        assert!(d < 64, "CRT/fixed-point mismatch fz={} acc={}", fz, acc);
        // congruences from scratch: (N(A) z0 + D(A)) = q D(A) z0 (mod q^2) for q in Q0, A = A_in u X
        let a: Vec<u64> = self.aset(st, x);
        let (da, na) = dn(&a);
        for &q in &st.q0 {
            let m = BigInt::from(self.m2[q]);
            let lhs = (&na * &z0 + &da).mod_floor(&m);
            let rhs = (&da * &z0 * self.small[q]).mod_floor(&m);
            assert!(lhs == rhs, "congruence fails at q={}", self.small[q]);
        }
        (z0, mm)
    }

    pub fn aset(&self, st: &ASetup, x: &[usize]) -> Vec<u64> {
        let mut a: Vec<u64> = st.ain.iter().map(|&i| self.small[i]).collect();
        a.extend(x.iter().map(|&i| self.pool[i]));
        a
    }

    // exact test of a pass.  stage: 1 = CRT ok; 2 = D(Q0) | D(Q); 3 = D(Q)/D(Q0) = D(I)[u] with the right counts; 4 = N(Q) = D(A) z0 (SURVIVOR)
    pub fn exact(&self, st: &ASetup, x: &[usize], acc: u64) -> (usize, String) {
        let (z0, _mm) = self.crt_exact(st, x, acc);
        let a = self.aset(st, x);
        let (da, na) = dn(&a);
        let dq = &na * &z0 + &da;
        let q0p: Vec<u64> = st.q0.iter().map(|&i| self.small[i]).collect();
        let (dq0, _) = dn(&q0p);
        let desc = format!("j={} A={:?} z0={}", st.j, a, z0);
        let (c, r) = dq.div_rem(&dq0);
        if !r.is_zero() {
            return (1, desc);
        }
        let mut c = c;
        let mut ip: Vec<u64> = vec![];
        for (k, &p) in self.pool.iter().enumerate() {
            if x.contains(&k) {
                continue;
            }
            let (qq, rr) = c.div_rem(&BigInt::from(p));
            if rr.is_zero() {
                c = qq;
                ip.push(p);
                if (&c % p).is_zero() {
                    return (2, desc);
                }
            }
        }
        let ni = ip.len();
        let mut q = q0p.clone();
        q.extend(ip.iter());
        if c.is_one() {
            if ni != 21 - st.j {
                return (2, desc);
            }
        } else {
            let u = match c.to_u64() {
                Some(u) => u,
                None => return (2, desc),
            };
            if !(u > 3000 && u <= 1 << 30 && is_prime_u64(u) && ni == 20 - st.j) {
                return (2, desc);
            }
            q.push(u);
        }
        q.sort();
        let (dqq, nqq) = dn(&q);
        assert!(dqq == dq);
        if nqq != &da * &z0 {
            return (3, desc);
        }
        (4, format!("SURVIVOR case=A {} Q={:?}", desc, q))
    }

    // run one item fully (production path); updates stats; returns survivor/pass lines
    pub fn run_item(&self, st: &ASetup, x: &[usize], xs_lo: i128, lnx: f64, s: &mut AStat, out: &mut Vec<String>) {
        s.items += 1;
        let ex = self.lnratio(st, xs_lo, lnx);
        if -ex < s.minmarg {
            s.minmarg = -ex;
        }
        if ex >= 0.0 {
            s.jfail += 1;
            out.push(format!("JFAIL j={} A={:?} lnratio={}", st.j, self.aset(st, x), ex));
            return;
        }
        let acc = match self.kernel(st, x) {
            None => {
                s.rej += 1;
                return;
            }
            Some(a) => a,
        };
        s.hash = s.hash.wrapping_add(mix(acc));
        if s.items % KCHK_EVERY == 0 {
            self.crt_exact(st, x, acc);
            s.kchk += 1;
        }
        let thr = ACtx::threshold(ex);
        if ACtx::passes(acc, thr) {
            s.pass += 1;
            let (stage, desc) = self.exact(st, x, acc);
            s.exact[stage] += 1;
            if stage == 4 {
                s.surv += 1;
            }
            out.push(format!("APASS stage={} {}", stage, desc));
        }
    }
}
