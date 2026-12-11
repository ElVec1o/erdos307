// mitm.rs : large-tail search (y > LCUT) for ALL cores of the branch "167 not in U" in ONE shared join.
//
// Core M (60 primes), tail y, Z = the side of the split that does not contain y, x = sigma(Z) = sum_{q in Z} 1/q,
// S = sigma(M).  sigma(a) sigma(b) = 1 reads  x (S - x + 1/y) = 1, so x is a root of X^2 - (S + 1/y) X + 1.
// For y > LCUT:  x in ( r-(S + 1/LCUT), r-(S) )  or  x in ( r+(S), r+(S + 1/LCUT) ).           (window)
// Exact modular conditions on Z (no y in them), for p | M:
//   (C1) p not in Z :  sum_{q in Z} q^-1 = 0 (mod p)                         [M_b | F(M_a)]
//   (C4) p in Z     :  P^2 (s_M - s) + P_M = 0 (mod p),  s = sum_{q in Z, q != p} q^-1,  P = prod_{q in Z, q != p} q,
//                      s_M, P_M the same over M.                              [y eliminated from a' = b, b' = a mod p]
//   p = 2: |Z| = [2 in Z] (mod 2).   p = 3 in Z: s = s_M + P_M (mod 3).
// Sharing: every core contains the first KL primes of SEQ (2..151, 163, 167, ...).  L = all subset sums of these
// (L1: first 16 primes, 2^16 sums;  L2: next KL-16, sorted).  A core contributes only the 2^(60-KL) sums v of its other
// primes; (l, v) is a hit when l + v lies in the window.  L is generated once, in value order, in fine slabs of 2^40
// units (unit = 2^-62), bucketed in cache; the queries of all cores are generated in the same order.
// Fixed point: 1/p -> floor(2^62/p); a sum of <= 60 terms is within 60 units below the true value; windows are
// widened by 64 units and computed with integer square roots (no floating point in any decision).
// Fast path = approximate window (2^16 units) + parity class + (C1) at 3..31 and (C4) at 3; every pair passing it is
// re-identified exactly, tested against the exact window and then against (C1)/(C4) at all primes of M.
//
// build: rustc -C opt-level=3 -C target-cpu=native mitm.rs -o mitm
// modes: test | vt FILE | win FILE KL LCUT | plan FILE KL LCUT EXCL | run FILE KL LCUT EXCL NT B0 B1 [NPLANT]
include!("common.rs");
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const FW: u32 = 40; // fine slab = 2^40 units
const BW: u32 = 26; // bucket = 2^26 units
const OB: u32 = BW - 8; // stored offset resolution inside a bucket
const MBW: u64 = (1 << BW) - 1;
const NCL: usize = 12; // classes (lambda, [3 in l], s_3(l)) of an L element
const NB: usize = 1 << (FW - BW);
const DMAX: u64 = 1 << 30; // widest sub-window
const XB: usize = (DMAX >> BW) as usize;
const CF: usize = 8; // fine slabs per coarse slab (8 instead of 32: the query buffer of a coarse slab is 4 times smaller)
const CW: u32 = FW + 3;
const BLKW: u32 = CW + 10; // block = 1024 coarse slabs = 2^53 units
const _: () = assert!(CF == 1 << (CW - FW) && BLKW == 53);
const M24: u64 = (1 << BW) - 1;
const MA: u64 = 1155;
const MB: u64 = 221;
const MC: u64 = 437;
const MD: u64 = 899;
const ST38: u64 = (1 << 38) - 1;
const SMALL: [u64; 10] = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31];

#[inline(always)]
fn sadd(x: u64, y: u64) -> u64 {
    let mut a = (x & 0x7FF) + (y & 0x7FF);
    if a >= MA {
        a -= MA
    }
    let mut b = ((x >> 11) & 0xFF) + ((y >> 11) & 0xFF);
    if b >= MB {
        b -= MB
    }
    let mut c = ((x >> 19) & 0x1FF) + ((y >> 19) & 0x1FF);
    if c >= MC {
        c -= MC
    }
    let mut d = ((x >> 28) & 0x3FF) + ((y >> 28) & 0x3FF);
    if d >= MD {
        d -= MD
    }
    a | b << 11 | c << 19 | d << 28
}
fn grp_res(q: u64, ps: &[u64], m: u64) -> u64 {
    for r in 0..m {
        if ps.iter().all(|&p| r % p == if q == p { 0 } else { inv_mod_prime(q % p, p) }) {
            return r;
        }
    }
    unreachable!()
}
fn prime_state_slow(q: u64) -> u64 {
    grp_res(q, &[3, 5, 7, 11], MA) | grp_res(q, &[13, 17], MB) << 11 | grp_res(q, &[19, 23], MC) << 19 | grp_res(q, &[29, 31], MD) << 28
}
struct Gt {
    pst: Vec<u64>,  // by prime value
    idx: Vec<u16>,  // by prime value -> index
    np: usize,
    inv: Vec<u16>,  // inv[i*np + k] = primes[k]^-1 mod primes[i] (0 if equal)
    res: Vec<u16>,  // primes[k] mod primes[i]
}
static GT: std::sync::OnceLock<Gt> = std::sync::OnceLock::new();
fn gt() -> &'static Gt {
    GT.get_or_init(|| {
        let ps: Vec<u64> = (2..16000u64).filter(|&n| (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0)).collect();
        let np = ps.len();
        let mut pst = vec![0u64; 16000];
        let mut idx = vec![u16::MAX; 16000];
        let mut inv = vec![0u16; np * np];
        let mut res = vec![0u16; np * np];
        for (i, &p) in ps.iter().enumerate() {
            pst[p as usize] = prime_state_slow(p);
            idx[p as usize] = i as u16;
            for (k, &q) in ps.iter().enumerate() {
                res[i * np + k] = (q % p) as u16;
                inv[i * np + k] = if q == p { 0 } else { inv_mod_prime(q % p, p) as u16 };
            }
        }
        Gt { pst, idx, np, inv, res }
    })
}
fn prime_state(q: u64) -> u64 {
    gt().pst[q as usize]
}
fn set_state(ps: &[u64], mask: u64) -> (u64, u64) {
    let mut st = 0;
    let mut par = 0;
    for (i, &q) in ps.iter().enumerate() {
        if (mask >> i) & 1 == 1 {
            st = sadd(st, prime_state(q));
            par ^= 1;
        }
    }
    (st, par)
}
fn inv62(p: u64) -> u64 {
    (1u64 << 62) / p
}
/// sorted subset sums with masks
fn subset_sorted(vals: &[u64]) -> (Vec<u64>, Vec<u32>) {
    let mut s = vec![0u64];
    let mut m = vec![0u32];
    for (i, &v) in vals.iter().enumerate() {
        let n = s.len();
        let mut s2 = Vec::with_capacity(2 * n);
        let mut m2 = Vec::with_capacity(2 * n);
        let (mut a, mut b) = (0, 0);
        while a < n || b < n {
            if b >= n || (a < n && s[a] <= s[b] + v) {
                s2.push(s[a]);
                m2.push(m[a]);
                a += 1;
            } else {
                s2.push(s[b] + v);
                m2.push(m[b] | 1 << i);
                b += 1;
            }
        }
        s = s2;
        m = m2;
    }
    (s, m)
}
fn isqrt_floor(n: u128) -> u128 {
    if n == 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as u128; // starting guess only; corrected exactly below
    while x * x > n {
        x -= 1;
    }
    while (x + 1) * (x + 1) <= n {
        x += 1;
    }
    x
}
fn isqrt_ceil(n: u128) -> u128 {
    let f = isqrt_floor(n);
    if f * f == n {
        f
    } else {
        f + 1
    }
}
/// windows for the fixed-point value of x: [lo-, hi-], [lo+, hi+]  (units 2^-62, already widened)
fn windows(pr: &[u64], lcut: u64) -> [u64; 4] {
    let s_lo: u64 = pr.iter().map(|&p| inv62(p)).sum();
    let s_hi2: u64 = s_lo + pr.len() as u64 + (1u64 << 62) / lcut + 1;
    let four: u128 = 1u128 << 126;
    let sq = |s: u64| -> Option<u128> {
        let t = s as u128 * s as u128;
        if t >= four {
            Some(t - four)
        } else {
            None
        }
    };
    let one = 1u64 << 62;
    let rm_hi = match sq(s_lo) {
        Some(d) => ((s_lo as u128 - isqrt_floor(d)) / 2 + 1) as u64,
        None => one,
    }
    .min(one);
    let d2 = match sq(s_hi2) {
        Some(d) => d,
        None => return [0; 4], // S + 1/LCUT < 2: only for synthetic test cores, which carry explicit windows
    };
    let rm_lo = ((s_hi2 as u128 - isqrt_ceil(d2)) / 2 - 1) as u64;
    let rp_lo = match sq(s_lo) {
        Some(d) => ((s_lo as u128 + isqrt_floor(d)) / 2 - 1) as u64,
        None => s_lo / 2 - 1,
    };
    let rp_hi = ((s_hi2 as u128 + isqrt_ceil(d2)) / 2 + 1) as u64;
    [rm_lo - 64, rm_hi + 64, rp_lo - 64, rp_hi + 64]
}

struct CoreX {
    id: usize,
    pr: Vec<u64>,
    miss: u32,
    v1val: Vec<u64>,
    v1st: Vec<u64>, // state | par << 63
    sm: Vec<u64>,
    pim: Vec<u64>,
    kappa3: u64,
    pos_l: Vec<u8>,
    pos_v1: Vec<u8>,
    pos_u2: Vec<u8>,
    gi: Vec<u16>,
    sigv: u64,
}
struct Src {
    core: u32,
    base: u64,
    d: u64,
    off: usize,
    n: usize,
    all: bool,
    plant: u64, // expected Z mask (0 = not planted)
    kmin: u64,
    k3: u64,
}
struct Ctx {
    n1: usize,
    kl: usize,
    seq: Vec<u64>,
    l1val: Vec<u64>,
    l1mask: Vec<u32>,
    l1tab: Vec<u64>,
    l2val: Vec<u64>,
    l2mask: Vec<u32>,
    l2st: Vec<u64>,
    u2val: Vec<u64>,
    u2mask: Vec<u32>,
    u2st: Vec<u64>,
    ok_a: Vec<u8>,
    ok_b: Vec<u8>,
    ok_c: Vec<u8>,
    ok_d: Vec<u8>,
    cores: Vec<CoreX>,
    srcs: Vec<Src>,
    nslots: usize,
    band_lo: u64,
    nblocks: usize,
    sd: Vec<u32>,  // per source: d | kappa3 << 30
    sall: Vec<u8>, // per source: unfiltered (test / planted)
}
fn fin(ctx: &mut Ctx) {
    ctx.sd = ctx.srcs.iter().map(|s| { assert!(s.d < (1 << 30) && s.k3 < 3); s.d as u32 | (s.k3 as u32) << 30 }).collect();
    ctx.sall = ctx.srcs.iter().map(|s| s.all as u8).collect();
}
/// state of l = l1 + l2: (packed residues, pattern of the small primes in l1, lambda)
#[inline(always)]
fn lstate(t1: u64, s2: u64) -> (u64, u64, u64) {
    (sadd(t1 & ST38, s2 & ST38), (t1 >> 38) & 0x3FF, ((t1 >> 48) ^ (s2 >> 63)) & 1)
}
#[inline(always)]
fn elem_class(zl: u64, pat: u64, lam: u64) -> usize {
    (lam | (pat & 1) << 1 | ((zl & 0x7FF) % 3) << 2) as usize
}
/// the two classes of l compatible with a query v at p = 2 and p = 3:
/// 3 not in l: s_3(l) = -s_3(v);  3 in l: s_3(l) = kappa - s_3(v);  lambda(l) = mu(v)
#[inline(always)]
fn query_classes(vst: u64, mu: u64, k3: u64) -> [usize; 2] {
    let s3 = (vst & 0x7FF) % 3;
    [(mu | ((3 - s3) % 3) << 2) as usize, (mu | 2 | ((k3 + 3 - s3) % 3) << 2) as usize]
}
#[inline(always)]
fn abc_ok(ctx: &Ctx, zl28: u64, pat8: u64, vst: u64, k3: u64) -> bool {
    let z = sadd(zl28, vst & ST38);
    ctx.ok_a[((k3 * 16 + (pat8 & 15)) * MA + (z & 0x7FF)) as usize] != 0
        && ctx.ok_b[((((pat8 >> 4) & 3) * MB) + ((z >> 11) & 0xFF)) as usize] != 0
        && ctx.ok_c[((((pat8 >> 6) & 3) * MC) + ((z >> 19) & 0x1FF)) as usize] != 0
}
fn seq_primes() -> Vec<u64> {
    let mut v = vec![];
    for n in 2..16000u64 {
        if n != 167 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0) {
            v.push(n);
        }
    }
    v
}
/// s_p(Z), P_p(Z) over q in Z, q != p (direct, by modular inverses)
fn sp_pp(pr: &[u64], zm: u64, p: u64) -> (u64, u64) {
    let (mut s, mut pi) = (0u64, 1u64);
    for (i, &q) in pr.iter().enumerate() {
        if (zm >> i) & 1 == 1 && q != p {
            s = (s + inv_mod_prime(q % p, p)) % p;
            pi = pi * (q % p) % p;
        }
    }
    (s, pi)
}
/// exact condition at the prime pr[idx] for the y-free side Z (mask over pr)
fn cond_at(c: &CoreX, zm: u64, idx: usize) -> bool {
    let p = c.pr[idx];
    let inz = (zm >> idx) & 1 == 1;
    if p == 2 {
        return (zm.count_ones() as u64 & 1) == inz as u64;
    }
    let (s, pi) = sp_pp(&c.pr, zm, p);
    if !inz {
        s == 0
    } else {
        (pi * pi % p * ((c.sm[idx] + p - s) % p) + c.pim[idx]) % p == 0
    }
}
/// number of primes of M (ascending) passed before the first failure; == len means all conditions hold
/// same as cond_at, with the global inverse table
fn cond_fast(c: &CoreX, zm: u64, idx: usize) -> bool {
    let p = c.pr[idx] as u32;
    let inz = (zm >> idx) & 1 == 1;
    if p == 2 {
        return (zm.count_ones() as u64 & 1) == inz as u64;
    }
    let g = gt();
    let row = c.gi[idx] as usize * g.np;
    let (mut s, mut pi) = (0u32, 1u32);
    let mut m = zm & !(1u64 << idx);
    while m != 0 {
        let k = m.trailing_zeros() as usize;
        m &= m - 1;
        let gk = row + c.gi[k] as usize;
        s += g.inv[gk] as u32;
        pi = pi * g.res[gk] as u32 % p;
    }
    s %= p;
    if !inz {
        s == 0
    } else {
        (pi * pi % p * ((c.sm[idx] as u32 + p - s) % p) + c.pim[idx] as u32) % p == 0
    }
}
#[inline(always)]
fn fast_ok(ctx: &Ctx, t: u64, est: u64, vst: u64, k3: u64) -> bool {
    let z = sadd(sadd(t & ST38, est & ST38), vst & ST38);
    let pat = (t >> 38) & 0x3FF;
    ctx.ok_a[((k3 * 16 + (pat & 15)) * MA + (z & 0x7FF)) as usize] != 0
        && ctx.ok_b[((((pat >> 4) & 3) * MB) + ((z >> 11) & 0xFF)) as usize] != 0
        && ctx.ok_c[((((pat >> 6) & 3) * MC) + ((z >> 19) & 0x1FF)) as usize] != 0
        && ctx.ok_d[((((pat >> 8) & 3) * MD) + ((z >> 28) & 0x3FF)) as usize] != 0
}
fn verify(c: &CoreX, zm: u64) -> usize {
    for idx in 0..c.pr.len() {
        if !cond_fast(c, zm, idx) {
            return idx;
        }
    }
    c.pr.len()
}

fn build(seq: Vec<u64>, n1: usize, kl: usize, nv2: usize, raw: Vec<(usize, Vec<u64>, Vec<(u64, u64, bool)>)>, lcut: u64) -> Ctx {
    // raw: (id, primes, explicit windows (lo, hi, all)) ; if the window list is empty the two true windows are used
    assert!(n1 >= 11 && n1 <= 16 && kl > n1 && kl - n1 <= 26);
    let lp1: Vec<u64> = seq[..n1].to_vec();
    let lp2: Vec<u64> = seq[n1..kl].to_vec();
    let p2: Vec<u64> = seq[kl..kl + nv2].to_vec();
    let (l1val, l1mask) = subset_sorted(&lp1.iter().map(|&p| inv62(p)).collect::<Vec<_>>());
    let l1tab: Vec<u64> = l1mask
        .iter()
        .map(|&m| {
            let (st, par) = set_state(&lp1, m as u64);
            let mut pat = 0u64;
            for (b, &sp) in SMALL.iter().enumerate() {
                let i = lp1.iter().position(|&q| q == sp).unwrap();
                pat |= (((m >> i) & 1) as u64) << b;
            }
            let lam = par ^ (m & 1) as u64; // lp1[0] = 2
            st | pat << 38 | lam << 48
        })
        .collect();
    let (l2val, l2mask) = subset_sorted(&lp2.iter().map(|&p| inv62(p)).collect::<Vec<_>>());
    let ps2: Vec<u64> = lp2.iter().map(|&q| prime_state(q)).collect();
    let l2st: Vec<u64> = l2mask
        .iter()
        .map(|&m| {
            let (mut st, mut par) = (0u64, 0u64);
            let mut mm = m;
            while mm != 0 {
                let i = mm.trailing_zeros() as usize;
                st = sadd(st, ps2[i]);
                par ^= 1;
                mm &= mm - 1;
            }
            st | par << 63
        })
        .collect();
    let (u2val, u2mask) = subset_sorted(&p2.iter().map(|&p| inv62(p)).collect::<Vec<_>>());
    let u2st: Vec<u64> = u2mask
        .iter()
        .map(|&m| {
            let (st, par) = set_state(&p2, m as u64);
            st | par << 63
        })
        .collect();
    // ok tables
    let mut ok_a = vec![0u8; 3 * 16 * MA as usize];
    for k in 0..3u64 {
        for pat in 0..16u64 {
            for s in 0..MA {
                let mut ok = true;
                for (b, &p) in [3u64, 5, 7, 11].iter().enumerate() {
                    let inz = (pat >> b) & 1 == 1;
                    if !inz && s % p != 0 {
                        ok = false;
                    }
                    if inz && p == 3 && s % 3 != k {
                        ok = false;
                    }
                }
                ok_a[((k * 16 + pat) * MA + s) as usize] = ok as u8;
            }
        }
    }
    let mk2 = |ps: [u64; 2], m: u64| -> Vec<u8> {
        let mut t = vec![0u8; 4 * m as usize];
        for pat in 0..4u64 {
            for s in 0..m {
                let ok = (0..2).all(|b| (pat >> b) & 1 == 1 || s % ps[b] == 0);
                t[(pat * m + s) as usize] = ok as u8;
            }
        }
        t
    };
    let ok_b = mk2([13, 17], MB);
    let ok_c = mk2([19, 23], MC);
    let ok_d = mk2([29, 31], MD);
    let mut cores = vec![];
    let mut srcs: Vec<Src> = vec![];
    let mut nslots = 0usize;
    for (id, pr, wins) in raw {
        assert!(seq[..kl].iter().all(|p| pr.contains(p)));
        assert!(pr.len() <= 60);
        let pos = |q: u64| pr.iter().position(|&x| x == q).unwrap() as u8;
        let pos_l: Vec<u8> = seq[..kl].iter().map(|&q| pos(q)).collect();
        let mut miss = 0u32;
        let mut pos_u2 = vec![255u8; nv2];
        for (b, &q) in p2.iter().enumerate() {
            if pr.contains(&q) {
                pos_u2[b] = pos(q);
            } else {
                miss |= 1 << b;
            }
        }
        let v1pr: Vec<u64> = pr.iter().cloned().filter(|q| !seq[..kl].contains(q) && !p2.contains(q)).collect();
        assert!(v1pr.len() <= 12, "V1 too large");
        let pos_v1: Vec<u8> = v1pr.iter().map(|&q| pos(q)).collect();
        let n = 1usize << v1pr.len();
        let mut v1val = vec![0u64; n];
        let mut v1st = vec![0u64; n];
        for j in 0..n {
            v1val[j] = (0..v1pr.len()).filter(|b| (j >> b) & 1 == 1).map(|b| inv62(v1pr[b])).sum();
            let (st, par) = set_state(&v1pr, j as u64);
            v1st[j] = st | par << 63;
        }
        let full: u64 = if pr.len() == 64 { !0 } else { (1u64 << pr.len()) - 1 };
        let mut sm = vec![0u64; pr.len()];
        let mut pim = vec![0u64; pr.len()];
        for i in 0..pr.len() {
            let (s, pi) = sp_pp(&pr, full, pr[i]);
            sm[i] = s;
            pim[i] = pi;
        }
        let i3 = pos(3) as usize;
        let kappa3 = (sm[i3] + pim[i3]) % 3;
        let win = if wins.is_empty() { windows(&pr, lcut) } else { [0; 4] };
        let gi: Vec<u16> = pr.iter().map(|&q| gt().idx[q as usize]).collect();
        assert!(gi.iter().all(|&x| x != u16::MAX));
        let ci = cores.len() as u32;
        let sig_v: u64 = pr.iter().filter(|q| !seq[..kl].contains(q)).map(|&q| inv62(q)).sum();
        let mut wl: Vec<(u64, u64, bool, u64)> = vec![];
        if wins.is_empty() {
            if win[1] >= win[2] {
                wl.push((win[0], win[3], false, 0));
            } else {
                wl.push((win[0], win[1], false, 0));
                wl.push((win[2], win[3], false, 0));
            }
        } else {
            for &(lo, hi, all) in &wins {
                wl.push((lo, hi, all, 0));
            }
        }
        for (lo, hi, all, plant) in wl {
            let mut b = lo;
            while b <= hi {
                let d = (DMAX - 1).min(hi - b);
                srcs.push(Src { core: ci, base: b, d, off: nslots, n, all, plant, kmin: b - sig_v, k3: kappa3 });
                nslots += n;
                b += DMAX;
            }
        }
        cores.push(CoreX { id, pr, miss, v1val, v1st, sm, pim, kappa3, pos_l, pos_v1, pos_u2, gi, sigv: sig_v });
    }
    assert!(srcs.len() < (1 << 20));
    let kmin = srcs.iter().map(|s| s.kmin).min().unwrap();
    let kmax = srcs.iter().map(|s| s.base).max().unwrap();
    let band_lo = (kmin >> BLKW) << BLKW;
    let nblocks = (((kmax - band_lo) >> BLKW) + 1) as usize;
    let mut ctx = Ctx { n1, kl, seq, l1val, l1mask, l1tab, l2val, l2mask, l2st, u2val, u2mask, u2st, ok_a, ok_b, ok_c, ok_d, cores, srcs, nslots, band_lo, nblocks, sd: vec![], sall: vec![] };
    fin(&mut ctx);
    ctx
}

#[derive(Default, Clone)]
struct Stats {
    nl: u64,
    nq: u64,
    nwin: u64,
    npre: u64,
    nexact: u64,
    nfull: u64,
    hash: u64,
    slabs: u64,
    tq: f64,
    tl: f64,
    tk: f64,
    planted: Vec<u32>,
    fulls: Vec<(usize, u64)>,
}
fn mix(id: usize, zm: u64) -> u64 {
    let mut z = (id as u64).wrapping_mul(0x9E3779B97F4A7C15) ^ zm;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}
fn zmask(ctx: &Ctx, c: &CoreX, i1: usize, i2: usize, j: usize, pt: usize) -> u64 {
    let mut zm = 0u64;
    let m1 = ctx.l1mask[i1];
    for b in 0..ctx.n1 {
        if (m1 >> b) & 1 == 1 {
            zm |= 1 << c.pos_l[b];
        }
    }
    let m2 = ctx.l2mask[i2];
    for b in 0..(ctx.kl - ctx.n1) {
        if (m2 >> b) & 1 == 1 {
            zm |= 1 << c.pos_l[ctx.n1 + b];
        }
    }
    for b in 0..c.pos_v1.len() {
        if (j >> b) & 1 == 1 {
            zm |= 1 << c.pos_v1[b];
        }
    }
    let mu = ctx.u2mask[pt];
    for b in 0..c.pos_u2.len() {
        if (mu >> b) & 1 == 1 {
            assert!(c.pos_u2[b] != 255);
            zm |= 1 << c.pos_u2[b];
        }
    }
    zm
}
fn process(ctx: &Ctx, si: usize, i1: usize, i2: usize, j: usize, pt: usize, st: &mut Stats) {
    let s = &ctx.srcs[si];
    let c = &ctx.cores[s.core as usize];
    let x = ctx.l1val[i1] + ctx.l2val[i2] + c.v1val[j] + ctx.u2val[pt];
    if x < s.base || x > s.base + s.d {
        return;
    }
    st.nexact += 1;
    let zm = zmask(ctx, c, i1, i2, j, pt);
    st.hash ^= mix(c.id, zm);
    if s.plant != 0 && zm == s.plant {
        st.planted.push(si as u32);
    }
    if verify(c, zm) == c.pr.len() {
        st.nfull += 1;
        st.fulls.push((c.id, zm));
    }
}

struct Tls {
    lptr: Vec<u32>,
    nextkey: Vec<u64>,
    ptr: Vec<i32>,
    qbuf: Vec<Vec<u128>>,
    tmp: Vec<(u32, u64)>,
    cnt: Vec<Vec<u32>>,
    elems: Vec<Vec<u64>>,
    cur: Vec<Vec<u32>>,
    active: Vec<u32>,
}
fn new_tls(ctx: &Ctx) -> Tls {
    Tls {
        lptr: vec![0; ctx.l1val.len()],
        nextkey: vec![u64::MAX; ctx.nslots],
        ptr: vec![-1; ctx.nslots],
        qbuf: (0..CF).map(|_| Vec::new()).collect(),
        tmp: Vec::new(),
        cnt: (0..NCL).map(|_| vec![0; NB + XB + 2]).collect(),
        elems: (0..NCL).map(|_| Vec::new()).collect(),
        cur: (0..NCL).map(|_| vec![0; NB + XB + 2]).collect(),
        active: Vec::new(),
    }
}

fn process_block(ctx: &Ctx, bi: usize, tl: &mut Tls) -> Stats {
    let mut st = Stats::default();
    let blo = ctx.band_lo + ((bi as u64) << BLKW);
    let bhi = blo + (1u64 << BLKW);
    for i1 in 0..ctx.l1val.len() {
        let a = ctx.l1val[i1];
        tl.lptr[i1] = if a >= blo { 0 } else { ctx.l2val.partition_point(|&v| v < blo - a) as u32 };
    }
    tl.active.clear();
    for (si, s) in ctx.srcs.iter().enumerate() {
        if s.kmin >= bhi || s.base < blo {
            continue;
        }
        tl.active.push(si as u32);
        let c = &ctx.cores[s.core as usize];
        for j in 0..s.n {
            let t = s.base - c.v1val[j];
            let slot = s.off + j;
            if t < blo {
                tl.nextkey[slot] = u64::MAX;
                tl.ptr[slot] = -1;
                continue;
            }
            let mut pt = ctx.u2val.partition_point(|&v| v <= t - blo) as i32 - 1;
            while pt >= 0 && (ctx.u2mask[pt as usize] & c.miss) != 0 {
                pt -= 1;
            }
            tl.ptr[slot] = pt;
            tl.nextkey[slot] = if pt < 0 { u64::MAX } else { t - ctx.u2val[pt as usize] };
        }
    }
    let l2n = ctx.l2val.len();
    for cs in 0..(1usize << (BLKW - CW)) {
        let clo = blo + ((cs as u64) << CW);
        let chi = clo + (1u64 << CW);
        // ---- queries of all sources with key in [clo, chi)
        let t0 = Instant::now();
        for q in tl.qbuf.iter_mut() {
            q.clear();
        }
        for &si in &tl.active {
            let s = &ctx.srcs[si as usize];
            if s.kmin >= chi || s.base < clo {
                continue;
            }
            let c = &ctx.cores[s.core as usize];
            for j in 0..s.n {
                let slot = s.off + j;
                while tl.nextkey[slot] < chi {
                    let key = tl.nextkey[slot];
                    let mut pt = tl.ptr[slot];
                    let f = ((key - clo) >> FW) as usize;
                    let off = key - clo - ((f as u64) << FW);
                    let a = c.v1st[j];
                    let b = ctx.u2st[pt as usize];
                    let vst = sadd(a & ST38, b & ST38);
                    let par = (a ^ b) >> 63;
                    let rec: u128 = off as u128
                        | (vst as u128) << 40
                        | (par as u128) << 78
                        | (si as u128) << 79
                        | (j as u128) << 99
                        | (pt as u128) << 111;
                    tl.qbuf[f].push(rec);
                    pt -= 1;
                    while pt >= 0 && (ctx.u2mask[pt as usize] & c.miss) != 0 {
                        pt -= 1;
                    }
                    tl.ptr[slot] = pt;
                    tl.nextkey[slot] = if pt < 0 { u64::MAX } else { s.base - c.v1val[j] - ctx.u2val[pt as usize] };
                }
            }
        }
        st.tq += t0.elapsed().as_secs_f64();
        for f in 0..CF {
            if tl.qbuf[f].is_empty() {
                continue;
            }
            st.slabs += 1;
            st.nq += tl.qbuf[f].len() as u64;
            let t1 = Instant::now();
            let flo = clo + ((f as u64) << FW);
            let fend = flo + (1u64 << FW) + DMAX; // L elements with value in [flo, fend)
            // ---- L elements of the slab, in 12 classes, bucketed by value
            tl.tmp.clear();
            for i1 in 0..ctx.l1val.len() {
                let a = ctx.l1val[i1];
                if a >= fend {
                    break;
                }
                let mut p = tl.lptr[i1] as usize;
                if a < flo {
                    let need = flo - a;
                    while p < l2n && ctx.l2val[p] < need {
                        p += 1;
                    }
                }
                tl.lptr[i1] = p as u32;
                let lim = fend - a;
                let t1v = ctx.l1tab[i1];
                let mut q = p;
                while q < l2n && ctx.l2val[q] < lim {
                    let off = a + ctx.l2val[q] - flo;
                    let (zl, pat, lm) = lstate(t1v, ctx.l2st[q]);
                    let cl = elem_class(zl, pat, lm) as u32;
                    let e = i1 as u64 | ((off >> OB) & 0xFF) << 16 | (zl & 0xFFF_FFFF) << 24 | (pat & 0xFF) << 52;
                    tl.tmp.push(((off >> BW) as u32 | cl << 16, e));
                    q += 1;
                }
            }
            st.nl += tl.tmp.len() as u64;
            for l in 0..NCL {
                for x in tl.cnt[l].iter_mut() {
                    *x = 0;
                }
            }
            for &(k, _) in &tl.tmp {
                tl.cnt[(k >> 16) as usize][(k & 0xFFFF) as usize + 1] += 1;
            }
            for l in 0..NCL {
                let c = &mut tl.cnt[l];
                for b in 1..c.len() {
                    c[b] += c[b - 1];
                }
                let tot = c[c.len() - 1] as usize;
                tl.elems[l].resize(tot, 0);
                tl.cur[l].copy_from_slice(&tl.cnt[l]);
            }
            for &(k, e) in &tl.tmp {
                let b = (k & 0xFFFF) as usize;
                let l = (k >> 16) as usize;
                let pos = tl.cur[l][b] as usize;
                tl.elems[l][pos] = e;
                tl.cur[l][b] += 1;
            }
            st.tl += t1.elapsed().as_secs_f64();
            // ---- lookups
            let t2 = Instant::now();
            let qb = std::mem::take(&mut tl.qbuf[f]);
            for &rec in &qb {
                let off = (rec & ((1u128 << 40) - 1)) as u64;
                let vst = ((rec >> 40) as u64) & ST38;
                let mu = ((rec >> 78) & 1) as u64;
                let si = ((rec >> 79) & 0xFFFFF) as usize;
                let sdv = ctx.sd[si];
                let d = (sdv & 0x3FFF_FFFF) as u64;
                let k3 = (sdv >> 30) as u64;
                let all = ctx.sall[si] != 0;
                let end = off + d;
                let b0 = (off >> BW) as usize;
                let b1 = (end >> BW) as usize;
                for cl in query_classes(vst, mu, k3) {
                    let cnt = &tl.cnt[cl];
                    let el = &tl.elems[cl];
                    for b in b0..=b1 {
                        for idx in cnt[b] as usize..cnt[b + 1] as usize {
                            let e = el[idx];
                            let eo = ((e >> 16) & 0xFF) << OB;
                            if b == b0 && eo + ((1 << OB) - 1) < (off & MBW) {
                                continue;
                            }
                            if b == b1 && eo > (end & MBW) {
                                continue;
                            }
                            st.nwin += 1;
                            if !all && !abc_ok(ctx, (e >> 24) & 0xFFF_FFFF, (e >> 52) & 0xFF, vst, k3) {
                                continue;
                            }
                            st.npre += 1;
                            // exact identity of the L element: value in [vlo, vlo + 2^OB)
                            let i1 = (e & 0xFFFF) as usize;
                            let vlo = flo + ((b as u64) << BW) + eo;
                            let a = ctx.l1val[i1];
                            let tlo = vlo.saturating_sub(a);
                            let thi = vlo + ((1 << OB) - 1) - a;
                            let mut i2 = ctx.l2val.partition_point(|&v| v < tlo);
                            let j = ((rec >> 99) & 0xFFF) as usize;
                            let pt = ((rec >> 111) & 0x7FFF) as usize;
                            while i2 < l2n && ctx.l2val[i2] <= thi {
                                let (zl, pat, lm) = lstate(ctx.l1tab[i1], ctx.l2st[i2]);
                                if (zl & 0xFFF_FFFF) == ((e >> 24) & 0xFFF_FFFF)
                                    && elem_class(zl, pat, lm) == cl
                                    && (all || fast_ok(ctx, ctx.l1tab[i1], ctx.l2st[i2], vst, k3))
                                {
                                    process(ctx, si, i1, i2, j, pt, &mut st);
                                }
                                i2 += 1;
                            }
                        }
                    }
                }
            }
            tl.qbuf[f] = qb;
            st.tk += t2.elapsed().as_secs_f64();
        }
    }
    st
}

fn run_blocks(ctx: &Ctx, nt: usize, b0: usize, b1: usize) -> Stats {
    let next = AtomicUsize::new(b0);
    let t0 = Instant::now();
    let res: Vec<Stats> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..nt)
            .map(|_| {
                let next = &next;
                sc.spawn(move || {
                    let mut tl = new_tls(ctx);
                    let mut tot = Stats::default();
                    loop {
                        let bi = next.fetch_add(1, Ordering::SeqCst);
                        if bi >= b1 {
                            break;
                        }
                        let s = process_block(ctx, bi, &mut tl);
                        println!(
                            "BLOCK {} slabs {} nL {} nQ {} win {} pre {} exact {} full {} hash {:016x} tq {:.1} tl {:.1} tk {:.1} wall {:.1}",
                            bi, s.slabs, s.nl, s.nq, s.nwin, s.npre, s.nexact, s.nfull, s.hash, s.tq, s.tl, s.tk, t0.elapsed().as_secs_f64()
                        );
                        for &(id, zm) in &s.fulls {
                            println!("FULL core {} zmask {:016x}", id, zm);
                        }
                        tot.nl += s.nl;
                        tot.nq += s.nq;
                        tot.nwin += s.nwin;
                        tot.npre += s.npre;
                        tot.nexact += s.nexact;
                        tot.nfull += s.nfull;
                        tot.hash ^= s.hash;
                        tot.slabs += s.slabs;
                        tot.tq += s.tq;
                        tot.tl += s.tl;
                        tot.tk += s.tk;
                        tot.planted.extend(s.planted);
                        tot.fulls.extend(s.fulls);
                    }
                    tot
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut tot = Stats::default();
    for s in res {
        tot.nl += s.nl;
        tot.nq += s.nq;
        tot.nwin += s.nwin;
        tot.npre += s.npre;
        tot.nexact += s.nexact;
        tot.nfull += s.nfull;
        tot.hash ^= s.hash;
        tot.slabs += s.slabs;
        tot.tq += s.tq;
        tot.tl += s.tl;
        tot.tk += s.tk;
        tot.planted.extend(s.planted);
        tot.fulls.extend(s.fulls);
    }
    tot
}

/// fast pre-filter (state tables) versus the direct conditions, on random pairs (no window)
fn pftest(ctx: &Ctx, n: usize) {
    let mut rng = Rng(0x0F0F_1234_ABCD_9876);
    let (mut pass, mut bad, mut par_ok) = (0u64, 0u64, 0u64);
    for _ in 0..n {
        let c = &ctx.cores[(rng.next() % ctx.cores.len() as u64) as usize];
        let i1 = (rng.next() % ctx.l1val.len() as u64) as usize;
        let i2 = (rng.next() % ctx.l2val.len() as u64) as usize;
        let j = (rng.next() % c.v1val.len() as u64) as usize;
        let pt = (rng.next() % ctx.u2val.len() as u64) as usize;
        if ctx.u2mask[pt] & c.miss != 0 {
            continue;
        }
        let vst = sadd(c.v1st[j] & ST38, ctx.u2st[pt] & ST38);
        let mu = (c.v1st[j] ^ ctx.u2st[pt]) >> 63;
        let lam = ((ctx.l1tab[i1] >> 48) ^ (ctx.l2st[i2] >> 63)) & 1;
        let (zl, pat, lm) = lstate(ctx.l1tab[i1], ctx.l2st[i2]);
        let qc = query_classes(vst, mu, c.kappa3);
        let ecl = elem_class(zl, pat, lm);
        let fast = (ecl == qc[0] || ecl == qc[1])
            && abc_ok(ctx, zl & 0xFFF_FFFF, pat & 0xFF, vst, c.kappa3)
            && fast_ok(ctx, ctx.l1tab[i1], ctx.l2st[i2], vst, c.kappa3);
        let zm = zmask(ctx, c, i1, i2, j, pt);
        let mut direct = cond_at(c, zm, 0);
        for (idx, &p) in c.pr.iter().enumerate() {
            if p == 3 || (SMALL.contains(&p) && (zm >> idx) & 1 == 0) {
                direct &= cond_at(c, zm, idx);
            }
        }
        if (lam == mu) != cond_at(c, zm, 0) {
            bad += 1;
        }
        if lam == mu {
            par_ok += 1;
        }
        if fast != direct {
            bad += 1;
        }
        if fast {
            pass += 1;
            // the table-based full conditions must agree with the direct ones as well
            for idx in 0..c.pr.len() {
                if cond_fast(c, zm, idx) != cond_at(c, zm, idx) {
                    bad += 1;
                }
            }
        }
    }
    println!("PFTEST samples {} prefilter-pass {} parity-ok {} mismatches {}  {}", n, pass, par_ok, bad, if bad == 0 { "PASS" } else { "FAIL" });
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn select(file: &str, seq: &[u64], kl: usize, excl: usize) -> (Vec<(usize, Vec<u64>, Vec<(u64, u64, bool)>)>, usize) {
    let cores = load_cores(file);
    let total = cores.len();
    let mut raw = vec![];
    for c in cores {
        let has = |k: usize| seq[..k].iter().all(|p| c.pr.contains(p));
        if has(kl) && !(excl > 0 && has(excl)) {
            raw.push((c.id, c.pr, vec![]));
        }
    }
    (raw, total)
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let seq = seq_primes();
    match a[1].as_str() {
        "test" => {
            // synthetic cores of 30 primes: brute force over all 2^30 subsets versus the join
            let (n1, kl, nv2) = (11usize, 20usize, 5usize);
            let wexp: u32 = if a.len() > 2 { a[2].parse().unwrap() } else { 38 }; // log2 of the test window width
            let mut rng = Rng(0x1234_5678_9ABC_DEF1);
            let mut raw = vec![];
            for t in 0..3usize {
                let mut pr: Vec<u64> = seq[..kl].to_vec();
                for b in 0..nv2 {
                    if !(t >= 1 && b == 2) && !(t == 2 && b == 4) {
                        pr.push(seq[kl + b]);
                    }
                }
                let mut k = kl + nv2 + t;
                while pr.len() < 30 {
                    pr.push(seq[k]);
                    k += 1 + (rng.next() % 3) as usize;
                }
                let mut wins = vec![];
                for w in 0..2 {
                    let lo = (1u64 << 62) / 100 * 80 + rng.next() % (1u64 << 50);
                    let hi = lo + (1u64 << wexp) + rng.next() % (1u64 << 30);
                    wins.push((lo, hi, w == 0));
                }
                raw.push((t, pr, wins));
            }
            let ctx = build(seq.clone(), n1, kl, nv2, raw, 1000);
            println!("test: {} cores, {} sources, {} slots, {} blocks", ctx.cores.len(), ctx.srcs.len(), ctx.nslots, ctx.nblocks);
            let tot = run_blocks(&ctx, 1, 0, ctx.nblocks);
            println!("JOIN  win {} pre {} exact {} full {} hash {:016x}", tot.nwin, tot.npre, tot.nexact, tot.nfull, tot.hash);
            // brute force, independent of every table of the join
            let (mut cnt, mut hash, mut nfull) = (0u64, 0u64, 0u64);
            let (mut cnt_all, mut cnt_pre) = (0u64, 0u64);
            for c in &ctx.cores {
                let iv: Vec<u64> = c.pr.iter().map(|&p| inv62(p)).collect();
                let lo_s: Vec<u64> = (0..1u64 << 15).map(|m| (0..15).filter(|b| (m >> b) & 1 == 1).map(|b| iv[b]).sum()).collect();
                let hi_s: Vec<u64> = (0..1u64 << 15).map(|m| (0..15).filter(|b| (m >> b) & 1 == 1).map(|b| iv[15 + b]).sum()).collect();
                // windows of this core, as given (sub-windows merged back)
                let mut ws: Vec<(u64, u64, bool)> = vec![];
                for s in ctx.srcs.iter().filter(|s| std::ptr::eq(&ctx.cores[s.core as usize], c)) {
                    match ws.last_mut() {
                        Some(w) if w.1 + 1 == s.base && w.2 == s.all => w.1 = s.base + s.d,
                        _ => ws.push((s.base, s.base + s.d, s.all)),
                    }
                }
                for h in 0..1u64 << 15 {
                    for l in 0..1u64 << 15 {
                        let x = hi_s[h as usize] + lo_s[l as usize];
                        for &(wlo, whi, all) in &ws {
                            if x >= wlo && x <= whi {
                                let zm = h << 15 | l;
                                // parity condition (p = 2)
                                if !cond_at(c, zm, 0) || !cond_at(c, zm, 1) {
                                    continue; // classes: p = 2 and p = 3 are built into the join
                                }
                                let mut pre = true;
                                for (idx, &p) in c.pr.iter().enumerate() {
                                    if p == 3 || (SMALL.contains(&p) && (zm >> idx) & 1 == 0) {
                                        pre &= cond_at(c, zm, idx);
                                    }
                                }
                                if all {
                                    cnt_all += 1;
                                } else if pre {
                                    cnt_pre += 1;
                                }
                                if all || pre {
                                    cnt += 1;
                                    hash ^= mix(c.id, zm);
                                    if verify(c, zm) == c.pr.len() {
                                        nfull += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            println!("BRUTE exact {} (all-window {} + prefiltered {}) full {} hash {:016x}", cnt, cnt_all, cnt_pre, nfull, hash);
            println!("TEST {}", if cnt == tot.nexact && hash == tot.hash && nfull == tot.nfull { "PASS" } else { "FAIL" });
            pftest(&ctx, 500000);
        }
        "vt" => {
            // per-prime verdicts for random Z on real cores, to be recomputed in GP from the definitions
            let vkl: usize = a[3].parse().unwrap();
            let (raw, _) = select(&a[2], &seq, vkl, 0);
            let ctx = build(seq.clone(), 16, vkl, 15.min(60 - vkl), raw.into_iter().step_by(700).collect(), 1_000_000_000_000);
            pftest(&ctx, 500000);
            let mut rng = Rng(0xDEAD_BEEF_1234_5678);
            for c in &ctx.cores {
                for _ in 0..5 {
                    let zm = rng.next() & ((1u64 << 60) - 1);
                    let bits: Vec<String> = (0..60).map(|i| (cond_at(c, zm, i) as u8).to_string()).collect();
                    assert!((0..60).all(|i| cond_at(c, zm, i) == cond_fast(c, zm, i)));
                    let z: Vec<String> = (0..60).filter(|i| (zm >> i) & 1 == 1).map(|i| c.pr[i].to_string()).collect();
                    println!("[{:?}, [{}], [{}]]", c.pr, z.join(","), bits.join(","));
                }
            }
        }
        "win" => {
            let kl: usize = a[3].parse().unwrap();
            let lcut: u64 = a[4].parse::<f64>().unwrap() as u64;
            let cores = load_cores(&a[2]);
            let _ = kl;
            for c in &cores {
                let w = windows(&c.pr, lcut);
                println!("[{}, {}, {}, {}, {}]", c.id + 1, w[0], w[1], w[2], w[3]);
            }
        }
        "plan" | "run" => {
            let kl: usize = a[3].parse().unwrap();
            let lcut: u64 = a[4].parse::<f64>().unwrap() as u64;
            let excl: usize = a[5].parse().unwrap();
            let (raw, total) = select(&a[2], &seq, kl, excl);
            let nsel = raw.len();
            let nplant: usize = if a[1] == "run" && a.len() > 9 { a[9].parse().unwrap() } else { 0 };
            let pf: bool = a.len() > 10 && a[10] == "pf"; // planted pairs that pass the fast filter, searched with the filter ON
            let t0 = Instant::now();
            let nv2 = 15.min(60 - kl);
            let mut ctx = build(seq.clone(), 16, kl, nv2, raw, lcut);
            if nplant > 0 {
                // planted pairs: random Z of real cores whose L-part falls in block B0; a tiny unfiltered window around sigma(Z)
                let b0: usize = a[7].parse().unwrap();
                let blo = ctx.band_lo + ((b0 as u64) << BLKW);
                let mut add: Vec<Src> = vec![];
                let mut nslots = ctx.nslots;
                let tmp = &ctx;
                let mut rng = Rng(0xABCD_EF01_2345_6789);
                let mut k = 0;
                while k < nplant {
                    let ci = (rng.next() % tmp.cores.len().min(5000) as u64) as usize;
                    let c = &tmp.cores[ci];
                    // one tenth of the plants have an empty L2 part (i2 = 0)
                    let (i1, i2) = if k < nplant / 10 {
                        let lo = tmp.l1val.partition_point(|&v| v < blo);
                        let hi = tmp.l1val.partition_point(|&v| v < blo + (1u64 << BLKW));
                        assert!(hi > lo, "no L1 value in the block");
                        (lo + (rng.next() % (hi - lo) as u64) as usize, 0usize)
                    } else {
                        let i1 = (rng.next() % tmp.l1val.len() as u64) as usize;
                        let target = blo + rng.next() % (1u64 << BLKW);
                        if target < tmp.l1val[i1] {
                            continue;
                        }
                        let i2 = tmp.l2val.partition_point(|&v| v < target - tmp.l1val[i1]);
                        if i2 >= tmp.l2val.len() {
                            continue;
                        }
                        (i1, i2)
                    };
                    let a1 = tmp.l1val[i1];
                    let key = a1 + tmp.l2val[i2];
                    if key < blo || key >= blo + (1u64 << BLKW) {
                        continue;
                    }
                    let j = (rng.next() % c.v1val.len() as u64) as usize;
                    let pt = (rng.next() % tmp.u2val.len() as u64) as usize;
                    if tmp.u2mask[pt] & c.miss != 0 {
                        continue;
                    }
                    let x = key + c.v1val[j] + tmp.u2val[pt];
                    let zm = zmask(&tmp, c, i1, i2, j, pt);
                    if !cond_at(c, zm, 0) || !cond_at(c, zm, 1) {
                        continue;
                    }
                    let n = c.v1val.len();
                    if pf && !c.pr.iter().enumerate().all(|(idx, &p)| !(p == 3 || (SMALL.contains(&p) && (zm >> idx) & 1 == 0)) || cond_at(c, zm, idx)) {
                        continue;
                    }
                    add.push(Src { core: ci as u32, base: x - 4096, d: 8192, off: nslots, n, all: !pf, plant: zm, kmin: x - 4096 - c.sigv, k3: c.kappa3 });
                    nslots += n;
                    k += 1;
                }
                ctx.srcs.extend(add);
                ctx.nslots = nslots;
                fin(&mut ctx);
                assert!(ctx.srcs.len() < (1 << 20));
            }
            let nsub: usize = ctx.srcs.len();
            let maxn = ctx.srcs.iter().map(|s| s.n).max().unwrap();
            println!(
                "cores in file (h=167) {}  selected (contain first {} of SEQ, excl {}) {}  sources {} slots {} max slots/source {}  blocks {}  band_lo {}  build {:.1}s",
                total, kl, excl, nsel, nsub, ctx.nslots, maxn, ctx.nblocks, ctx.band_lo, t0.elapsed().as_secs_f64()
            );
            if a[1] == "plan" {
                // per block: L elements, queries, expected element comparisons (density model, parity halved)
                let (mut tl, mut tq, mut tc) = (0f64, 0f64, 0f64);
                for bi in 0..ctx.nblocks {
                    let blo = ctx.band_lo + ((bi as u64) << BLKW);
                    let bhi = blo + (1u64 << BLKW);
                    let mut nl = 0u64;
                    for &a1 in &ctx.l1val {
                        if a1 >= bhi {
                            break;
                        }
                        let lo = if a1 >= blo { 0 } else { ctx.l2val.partition_point(|&v| v < blo - a1) };
                        let hi = ctx.l2val.partition_point(|&v| v < bhi - a1);
                        nl += (hi - lo) as u64;
                    }
                    let dens = nl as f64 / (1u64 << BLKW) as f64;
                    let (mut nq, mut cmp) = (0f64, 0f64);
                    for s in &ctx.srcs {
                        if s.kmin >= bhi || s.base < blo {
                            continue;
                        }
                        let c = &ctx.cores[s.core as usize];
                        let frac = 1.0 / (1u64 << c.miss.count_ones()) as f64;
                        let mut q = 0f64;
                        for j in 0..s.n {
                            let t = s.base - c.v1val[j];
                            if t < blo {
                                continue;
                            }
                            // key = t - u in [blo, bhi)  <=>  u in (t - bhi, t - blo]
                            let hi = ctx.u2val.partition_point(|&v| v <= t - blo);
                            let lo = if t >= bhi { ctx.u2val.partition_point(|&v| v <= t - bhi) } else { 0 };
                            q += (hi - lo) as f64 * frac;
                        }
                        nq += q;
                        cmp += q * (s.d as f64 + 65536.0) * dens / 2.0;
                    }
                    println!("PLAN block {} nL {} nQ {:.0} cmp {:.0}", bi, nl, nq, cmp);
                    if nq > 0.0 {
                        tl += nl as f64;
                    }
                    tq += nq;
                    tc += cmp;
                }
                println!("PLAN TOTAL nL {:.3e} nQ {:.3e} cmp {:.3e}  ({:.1}s)", tl, tq, tc, t0.elapsed().as_secs_f64());
                return;
            }
            let nt: usize = a[6].parse().unwrap();
            let b0: usize = a[7].parse().unwrap();
            let b1: usize = a[8].parse::<usize>().unwrap().min(ctx.nblocks);
            let tot = run_blocks(&ctx, nt, b0, b1);
            println!(
                "DONE blocks [{}, {}) of {}  KL {} LCUT {} cores {}  slabs {} nL {} nQ {} win {} pre {} exact {} FULL {}  cpu: tq {:.1} tl {:.1} tk {:.1}  wall {:.1}s",
                b0, b1, ctx.nblocks, kl, lcut, nsel, tot.slabs, tot.nl, tot.nq, tot.nwin, tot.npre, tot.nexact, tot.nfull, tot.tq, tot.tl, tot.tk, t0.elapsed().as_secs_f64()
            );
            if nplant > 0 {
                let mut found = tot.planted.clone();
                found.sort_unstable();
                found.dedup();
                println!("PLANT found {} of {} (filter {})", found.len(), nplant, if pf { "ON" } else { "off" });
            }
        }
        _ => panic!("mode"),
    }
}
