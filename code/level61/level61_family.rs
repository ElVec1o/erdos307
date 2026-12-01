// level61_family.rs : level-61 sectors by forced completion, run over a family of cores d.
// The reduction (fix the core d; recover the two largest primes) is due in its main lines to I. O. Bado.
// Level 61: |U| = 61, a = q d (q the largest prime of U, d squarefree), b = e, omega(e) = k = 60 - omega(d), e coprime to d d'.
// Sector identity: sigma(e) = t - d^2/(d' e) < t, t = d/d', e >= E_k = A_1...A_k (A_i = primes avoiding d d').  t_k = t - d^2/(d' E_k).
// Filters (all necessary):
//  F1  every prime <= 73 not dividing d is forced into e (T_62 - 1/73 < 2), so none may divide d'.
//  F2  mass feasible: S_k >= t_k  (K(d) <= k).
//  F3  at most one prime of e beyond the cutoff A_{N+1}:  S_{k-2} + 2/A_{N+1} < t_k   (needs S_{k-2} < t_k; cutoff chosen minimal+margin).
// Then e = R r, r = largest prime of e, R = k-1 primes all < cutoff, forced primes in R, and r = (d' R + d^2)/Delta, Delta = d R - d' R'
// is determined by R.  Window: t - 1/m < sigma(R) < t (m = max R).  A true solution has 1/(t - sigma(R)) integral to ~100 digits.
// Cores that fail F3 (two or more large primes possible) or exceed the node cap are listed as NOT DECIDED, never dropped.
// Build: rustc -O -o level61_family level61_family.rs     Run: level61_family PMAX WMAX node_cap > run.log
// Then: ./check_candidates.sh run.log checked.out   (exact check of every flagged leaf in PARI/GP)
// Paper: prop:level61cores.
use std::time::Instant;

const SH: u32 = 100;
const SL: u128 = 1000; // safety slack in ulps (1e-27): fixed-point floor errors are < 100 ulp; prunes and window use t +- SL, boundary leaves are flagged

fn primes_upto(n: usize) -> Vec<u64> {
    let mut s = vec![true; n + 1];
    let mut v = vec![];
    for i in 2..=n {
        if s[i] {
            v.push(i as u64);
            let mut j = i * i;
            while j <= n {
                s[j] = false;
                j += i;
            }
        }
    }
    v
}
fn nd_sq(d: u64, ps: &[u64]) -> u64 {
    // derivative of squarefree d with prime list ps
    ps.iter().map(|&p| d / p).sum()
}
// floor(num * 2^SH / den), den < 2^58, via 40-bit chunks (rem < 2^58, rem << 40 < 2^98)
fn frac_fixed(num: u64, den: u64) -> u128 {
    let q0 = (num / den) as u128;
    let mut rem = (num % den) as u128;
    let mut out: u128 = q0 << SH;
    let mut bits = SH as i32;
    while bits > 0 {
        let c = std::cmp::min(40, bits) as u32;
        rem <<= c;
        let dgt = rem / den as u128;
        rem %= den as u128;
        bits -= c as i32;
        out += dgt << bits;
    }
    out
}

struct Ctx<'a> {
    pool: &'a [u64],
    inv: &'a [u128],
    pre: &'a [u128],
    t: u128,
    leaves: u64,
    nodes: u64,
    limit: u64,
    aborted: bool,
    cands: Vec<(Vec<u64>, u128)>,
    rmax: f64,
    big_r: u64,
}
impl<'a> Ctx<'a> {
    fn rec(&mut self, idx: usize, left: usize, s: u128, chosen: &mut Vec<usize>) {
        if self.aborted {
            return;
        }
        self.nodes += 1;
        if self.nodes > self.limit {
            self.aborted = true;
            return;
        }
        if left == 0 {
            let m = self.pool[*chosen.last().unwrap()];
            let minv = (1u128 << SH) / m as u128;
            if s < self.t + SL && s + minv + SL > self.t {
                self.leaves += 1;
                let boundary = s + 2 * SL >= self.t;
                let x = if s < self.t { self.t - s } else { 1 };
                let r = (1u128 << SH) as f64 / x as f64;
                if r > self.rmax {
                    self.rmax = r;
                }
                if r > 1e9 {
                    self.big_r += 1; // fixed-point precision no longer enough for the 1e-6 test; flagged
                }
                let q = (1u128 << SH) / x;
                let rem = (1u128 << SH) - q * x;
                let frac = rem as f64 / x as f64;
                if boundary || frac < 1e-6 || frac > 1.0 - 1e-6 || r > 1e9 {
                    if self.cands.len() < 5000 {
                        self.cands.push((chosen.iter().map(|&i| self.pool[i]).collect(), x));
                    }
                }
            }
            return;
        }
        let n = self.pool.len();
        if idx + left > n {
            return;
        }
        let maxadd = self.pre[idx + left] - self.pre[idx];
        let minadd = self.pre[n] - self.pre[n - left];
        let lowthr = self.t.saturating_sub((1u128 << SH) / self.pool[idx] as u128 + SL);
        if s + maxadd <= lowthr || s + minadd >= self.t + SL {
            return;
        }
        for i in idx..=(n - left) {
            if s + self.pre[i + left] - self.pre[i] <= lowthr {
                break;
            }
            let ns = s + self.inv[i];
            if ns >= self.t + SL {
                continue;
            }
            chosen.push(i);
            self.rec(i + 1, left - 1, ns, chosen);
            chosen.pop();
            if self.aborted {
                return;
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let pmax: usize = args[1].parse().unwrap();
    let wmax: usize = args[2].parse().unwrap();
    let cap: u64 = args[3].parse().unwrap();
    let small = primes_upto(pmax);
    let all = primes_upto(3_000_000);
    let p73: Vec<u64> = all.iter().cloned().filter(|&p| p <= 73).collect();
    // generate squarefree d from `small` with 1 <= omega <= wmax
    let mut ds: Vec<(u64, Vec<u64>)> = vec![];
    let mut skipped_big = 0u64;
    let ns = small.len();
    for mask in 1u32..(1u32 << ns) {
        if mask.count_ones() as usize > wmax {
            continue;
        }
        let ps: Vec<u64> = (0..ns).filter(|&i| mask >> i & 1 == 1).map(|i| small[i]).collect();
        let d: u128 = ps.iter().map(|&p| p as u128).product();
        if d >= (1u128 << 58) {
            skipped_big += 1;
            continue;
        }
        ds.push((d as u64, ps));
    }
    println!("cores generated: {} (primes <= {}, omega <= {}), skipped as too large (d >= 2^58): {}", ds.len(), pmax, wmax, skipped_big);
    let (mut f1, mut f2, mut f3, mut run) = (0, 0, 0, 0);
    let mut summary: Vec<String> = vec![];
    let t0 = Instant::now();
    for (d, ps) in ds {
        let dp = nd_sq(d, &ps);
        if dp == 0 {
            continue;
        }
        let w = ps.len();
        let k = 60 - w; // omega(e)
        // F1
        let forced: Vec<u64> = p73.iter().cloned().filter(|&p| d % p != 0).collect();
        if forced.iter().any(|&p| dp % p == 0) {
            f1 += 1;
            continue;
        }
        // allowed primes A_i (avoid d d'), enough of them
        let allowed: Vec<u64> = all.iter().cloned().filter(|&p| d % p != 0 && dp % p != 0).take(150).collect();
        // S_k, S_{k-2}, E_k via f64 + exact-ish fixed point for the strict comparisons
        let tfix = frac_fixed(d, dp);
        let sfix = |m: usize| -> u128 { allowed[..m].iter().map(|&p| (1u128 << SH) / p as u128).sum() };
        // d^2/(d' E_k) in fixed point: E_k huge; use f64 log-domain, it is < 1e-60 for k >= 40
        let e_log10: f64 = allowed[..k].iter().map(|&p| (p as f64).log10()).sum();
        let eps_log10 = 2.0 * (d as f64).log10() - (dp as f64).log10() - e_log10;
        let eps_fix: u128 = if eps_log10 < -25.0 { 0 } else { u128::MAX };
        if eps_fix == u128::MAX {
            summary.push(format!("d={} omega={} NOT DECIDED (correction term not negligible, eps~1e{:.1})", d, w, eps_log10));
            continue;
        }
        let tk = tfix; // t_k = t - eps, eps < 1e-25 (below fixed-point resolution used in comparisons: 2^-100 ~ 8e-31 -> handled by margin below)
        // F2: S_k >= t_k  (use t - 1e-25 margin conservatively: require S_k + 1e-25 >= t)
        let margin: u128 = (1u128 << SH) / 10_000_000_000_000_000_000_000_000u128;
        if sfix(k) + margin < tk {
            f2 += 1;
            continue;
        }
        // F3: need S_{k-2} + 2/C < t_k - margin; C = ceil(2/gap * (1 + 1e-7)), gap = t - S_{k-2} - margin
        let s2 = sfix(k - 2);
        if s2 + margin >= tk {
            f3 += 1;
            summary.push(format!("d={} omega={} k={} NOT DECIDED by this method: S_(k-2) >= t (two or more large primes possible)", d, w, k));
            continue;
        }
        let gap = (tk - s2 - margin) as f64 / (1u128 << SH) as f64;
        let cut_f = 2.0 / gap * 1.0000001;
        if cut_f > 2_900_000.0 {
            summary.push(format!("d={} omega={} k={} NOT DECIDED: cutoff {:.3e} too large", d, w, k, cut_f));
            continue;
        }
        let cutoff = cut_f.ceil() as u64;
        if allowed[k - 3] > cutoff {
            summary.push(format!("d={} omega={} k={} NOT DECIDED: cutoff {} below A_(k-2) {}", d, w, k, cutoff, allowed[k - 3]));
            continue;
        }
        // pool: primes in (73, cutoff) avoiding d d'; forced already counted
        let pool: Vec<u64> = all.iter().cloned().filter(|&p| p > 73 && p < cutoff && d % p != 0 && dp % p != 0).collect();
        let need = (k - 1) as i64 - forced.len() as i64;
        if need < 0 || need as usize > pool.len() {
            summary.push(format!("d={} omega={} k={} NOT DECIDED: need={} pool={}", d, w, k, need, pool.len()));
            continue;
        }
        let need = need as usize;
        let inv: Vec<u128> = pool.iter().map(|&p| (1u128 << SH) / p as u128).collect();
        let mut pre = vec![0u128; pool.len() + 1];
        for i in 0..pool.len() {
            pre[i + 1] = pre[i] + inv[i];
        }
        let base: u128 = forced.iter().map(|&p| (1u128 << SH) / p as u128).sum();
        let mut c = Ctx { pool: &pool, inv: &inv, pre: &pre, t: tk, leaves: 0, nodes: 0, limit: cap, aborted: false, cands: vec![], rmax: 0.0, big_r: 0 };
        let ts = Instant::now();
        c.rec(0, need, base, &mut vec![]);
        run += 1;
        let line = format!(
            "d={} omega={} k={} d'={} cutoff={} pool={} need={} nodes={} leaves={} aborted={} rmax={:.2e} bigr={} cands={} secs={:.1}",
            d, w, k, dp, cutoff, pool.len(), need, c.nodes, c.leaves, c.aborted, c.rmax, c.big_r, c.cands.len(), ts.elapsed().as_secs_f64()
        );
        println!("RUN {}", line);
        for (v, x) in c.cands.iter() {
            println!("CAND d={} R_optional={:?} x_fixed={}", d, v, x);
        }
        if c.aborted {
            summary.push(format!("d={} NOT DECIDED: node cap hit ({} nodes)", d, c.nodes));
        }
    }
    println!("filters: F1 (a forced prime divides d') {}, F2 (mass infeasible) {}, F3 (S_(k-2) >= t) {}, decided runs {}, wall {:.1}s", f1, f2, f3, run, t0.elapsed().as_secs_f64());
    for s in summary.iter().take(400) {
        println!("ND {}", s);
    }
    println!("not-decided entries: {}", summary.len());
}
