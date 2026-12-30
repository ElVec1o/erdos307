// mitm_g2h1.rs (2026-12-27, build191/g2h1): mitm_tail44.rs (KL up to 44 packing) + G2 (several core files, ONE list per pass) + H1 (mod-8 join class, env H1=1).
// New env: H1=1 (class on), AUDIT=1 (per-hit mod-8 predicate, hash8 per file), BAND_LO (common block grid).  FILE may be a comma list a.txt,b.txt,... (G2).
// mB_tail.rs (2026-12-24): mitm_opt.rs of branch179 + the one-big-prime extension of branch173/mitm173.rs (a core may hold ONE
// prime >= TAB = 16000; its condition is evaluated exactly in u64, its contributions at the small primes come from binv/bres).
// For the tails units T1C of branch 179 (cores with u up to 3e6).  Header of mitm_opt follows.
// mitm_fast.rs : mitm.rs of code/level61c/branch157 with a faster join engine (2026-12-10); used in the branches 107-167 (paper, prop:l61branches).
// Same search, same accepted pairs, same BLOCK lines (slabs, nL, nQ, win, pre, exact, full, hash): only the timings
// differ.  Everything outside the section "Join engine (mitm_fast)" is mitm.rs, except: tables of the fast test in
// build(), s_M / P_M from the global tables, slots sorted by miss mask in fin(), PFTEST2, plant flavors wide / edge,
// branch prime from the environment (BRANCH_H and CORE_N = 60, no default; STRICT core loader, branch181 2026-12-25).
//
// Large-tail search (y > LCUT) for ALL cores of the branch "h not in U" in ONE shared join.
// Core M (60 primes), tail y, Z = the side of the split that does not contain y, x = sigma(Z) = sum_{q in Z} 1/q,
// S = sigma(M).  sigma(a) sigma(b) = 1 reads  x (S - x + 1/y) = 1, so x is a root of X^2 - (S + 1/y) X + 1.
// For y > LCUT:  x in ( r-(S + 1/LCUT), r-(S) )  or  x in ( r+(S), r+(S + 1/LCUT) ).           (window)
// Exact modular conditions on Z (no y in them), for p | M:
//   (C1) p not in Z :  sum_{q in Z} q^-1 = 0 (mod p)                         [M_b | F(M_a)]
//   (C4) p in Z     :  P^2 (s_M - s) + P_M = 0 (mod p),  s = sum_{q in Z, q != p} q^-1,  P = prod_{q in Z, q != p} q,
//                      s_M, P_M the same over M.                              [y eliminated from a' = b, b' = a mod p]
//   p = 2: |Z| = [2 in Z] (mod 2).   p = 3 in Z: s = s_M + P_M (mod 3).
// Sharing: every core contains the first KL primes of SEQ (the primes without h).  L = all subset sums of these
// (L1: first 16 primes, 2^16 sums;  L2: next KL-16, sorted).  A core contributes only the 2^(60-KL) sums v of its other
// primes; (l, v) is a hit when l + v lies in the window.
// Fixed point: 1/p -> floor(2^62/p); a sum of <= 60 terms is within 60 units below the true value; windows are
// widened by 64 units and computed with integer square roots (no floating point in any decision).
// Fast path = approximate window (cells of 2^18 units) + parity class + (C1) at 3..31 and (C4) at 3; every pair passing
// it is tested against the exact window and then against (C1)/(C4) at all primes of M (process, verify: unchanged).
//
// build: rustc -C opt-level=3 -C target-cpu=native mitm_fast.rs -o mitm_fast      (aarch64: NEON scan; else scalar)
// modes: test | vt FILE | win FILE KL LCUT | plan FILE KL LCUT EXCL
//        run FILE KL LCUT EXCL NT B0 B1 [NPLANT [pf|nopf [wide|edge]]]
include!("common.rs");
/// branch prime h (the smallest prime missing from U): environment variable BRANCH_H, NO default (branch181 pipeline: set by hconf.sh)
/// and CORE_N = 60 (primes per core, |U| = 61): this engine is for |U| = 61 only (|U| = 62: ../common/m62).
fn branch_h() -> u64 {
    let h: u64 = std::env::var("BRANCH_H").expect("BRANCH_H not set (source hconf.sh)").parse().expect("BRANCH_H");
    let cn: usize = std::env::var("CORE_N").expect("CORE_N not set (source hconf.sh)").parse().expect("CORE_N");
    assert!(cn == 60, "CORE_N = {} but this engine is for cores of 60 primes (|U| = 61)", cn);
    let isp = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    assert!(isp(h) && h > 61 && h < 3000);
    h
}
/// load_cores of common.rs for any branch.  STRICT (branch181): EVERY non-empty line must be a core of exactly 60 primes, ascending, distinct,
/// containing the prime before h and not h; anything else (mixed sizes, a file of another branch, an empty file) stops the program loudly.
fn load_cores_h(path: &str, h: u64) -> Vec<Core> {
    let isp = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    let prev = (2..h).rev().find(|&n| isp(n)).unwrap();
    let txt = fs::read_to_string(path).expect("read cores");
    let mut out = Vec::new();
    for (ln, line) in txt.lines().enumerate() {
        let t = line.trim().trim_start_matches('[').trim_end_matches(']');
        if t.is_empty() {
            continue;
        }
        let pr: Vec<u64> = t.split(',').map(|s| s.trim().parse::<u64>().unwrap_or_else(|_| panic!("{} line {}: not a number", path, ln + 1))).collect();
        assert!(pr.len() == 60, "{} line {}: {} primes, expected 60 (MIXED OR WRONG-SIZE INPUT): {}", path, ln + 1, pr.len(), line);
        assert!(pr.windows(2).all(|w| w[0] < w[1]), "{} line {}: primes not strictly ascending", path, ln + 1);
        assert!(pr.contains(&prev) && !pr.contains(&h), "{} line {}: core of another branch (needs {} and not {})", path, ln + 1, prev, h);
        let id = out.len();
        out.push(mk_core(id, pr));
    }
    assert!(!out.is_empty(), "{}: no cores", path);
    out
}
use std::convert::TryInto;
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const FW: u32 = 40; // fine slab = 2^40 units
const BW: u32 = 26; // bucket = 2^26 units
const OB: u32 = BW - 8; // stored offset resolution inside a bucket
const MBW: u64 = (1 << BW) - 1;
const NCL: usize = 96; // H1: 12 (lambda, [3 in l], s_3) x 8 ((sigma8(l) >> 1) | [2 in l] << 2); H1 off: only 0..11 are used
fn envflag(name: &str) -> bool {
    std::env::var(name).map(|v| v == "1").unwrap_or(false)
}
fn h1_mode() -> u8 {
    // H1=0 off; H1=1 classes (sigma8 >> 1, [2 in l]) with 4 probes; H1=2 the same without [2 in l] (needs T1 = 2 for every core of the pass: 2 probes, 48 classes)
    static F: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *F.get_or_init(|| match std::env::var("H1").as_deref() { Ok("0") | Err(_) => 0, Ok("1") => 1, Ok("2") => 2, Ok(v) => panic!("H1={} (use 0, 1, 2)", v) })
}
fn h1_on() -> bool {
    h1_mode() > 0
}
fn audit_on() -> bool {
    static F: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *F.get_or_init(|| envflag("AUDIT"))
}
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
const FPOS: [u32; 9] = [0, 3, 6, 10, 14, 19, 24, 29, 34]; // mitm_fast: bit position of the field of SMALL[1 + i]
const FWD: [u64; 9] = [7, 7, 15, 15, 31, 31, 31, 31, 31]; // and its mask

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
const TAB: usize = 16000; // primes below TAB are in the global tables; a core may have ONE prime >= TAB (mB_tail: the tails' u)
fn prime_state(q: u64) -> u64 {
    if (q as usize) < TAB { gt().pst[q as usize] } else { prime_state_slow(q) }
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
/// mitm_opt: same output as subset_sorted (masks as u64), built in place by backward merges (no second buffer)
fn subset_sorted_inplace(vals: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let tot = 1usize << vals.len();
    let mut s = vec![0u64; tot];
    let mut m = vec![0u64; tot];
    let mut n = 1usize;
    for (i, &v) in vals.iter().enumerate() {
        // merge s[0..n] (a) with s[0..n] + v (b) into s[0..2n], from the top; ascending ties: a before b
        let (mut a, mut b, mut k) = (n, n, 2 * n);
        while k > 0 {
            k -= 1;
            if a == 0 || (b > 0 && s[b - 1] + v >= s[a - 1]) {
                b -= 1;
                s[k] = s[b] + v;
                m[k] = m[b] | 1 << i;
            } else {
                a -= 1;
                s[k] = s[a];
                m[k] = m[a];
            }
        }
        n *= 2;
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
    sm: Vec<u16>,  // mitm_opt: u16 (values < p < 16000)
    pim: Vec<u16>,
    kappa3: u64,
    pos_l: Vec<u8>,
    pos_v1: Vec<u8>,
    pos_u2: Vec<u8>,
    gi: Vec<u16>,
    bigi: usize,    // index in pr of the prime >= TAB (usize::MAX: none)
    bbit: u64,      // 1 << bigi (0: none)
    bsm: u64,       // s_M, P_M modulo pr[bigi] (sm/pim are u16 and hold 0 there)
    bpim: u64,
    binv: Vec<u16>, // binv[idx] = (pr[bigi] mod pr[idx])^-1 mod pr[idx], idx != bigi, pr[idx] odd
    bres: Vec<u16>, // bres[idx] = pr[bigi] mod pr[idx]
    sigv: u64,
    fi: u16,  // G2: index of the core file
    t1: u64,  // H1: target of sigma8(Z) when 2 in Z (the target is 2 when 2 is not in Z)
    mid: usize, // index of the list of admissible U2 subsets (by miss mask)
}
/// U2 subsets that avoid a given set of missing primes, in value order
struct Vl {
    miss: u32,
    val: Vec<u64>,
    st: Vec<u64>,
    pt: Vec<u16>,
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
    l2st: Vec<u64>, // gonogo: state (bits 0..37) | parity << 63 ; the L2 mask is in l2mask (28 bits)
    l2mask: Vec<u32>,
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
    te_a: Box<[u64; 2048]>, // packed state -> fields s_p, p = 5..31 (element side) (tables padded to a power of two: the index masks bound them)
    te_b: Box<[u64; 256]>,
    te_c: Box<[u64; 512]>,
    te_d: Box<[u64; 1024]>,
    tq_a: Box<[u64; 2048]>, // packed state -> fields -s_p (query side); tq_a also carries s_3 in bits 62..63
    tq_b: Box<[u64; 256]>,
    tq_c: Box<[u64; 512]>,
    tq_d: Box<[u64; 1024]>,
    pm: Box<[u64; 512]>,  // pattern of 5..31 in l -> mask of the fields of the primes not in l
    ctab: [[u8; 4]; 4], // [kappa3][s_3(v)] -> (3 - s3) % 3 | ((kappa3 + 3 - s3) % 3) << 2
    vl: Vec<Vl>,
    mt: Vec<Vec<u64>>, // mitm_opt: per miss mask, slots sorted by t: t
    mj: Vec<Vec<u32>>, // ... and si | j << 20 (v1st, k3, all, d are read from the source and its core)
}
fn fin(ctx: &mut Ctx) {
    ctx.sd = ctx.srcs.iter().map(|s| { assert!(s.d < (1 << 30) && s.k3 < 3); s.d as u32 | (s.k3 as u32) << 30 }).collect();
    ctx.sall = ctx.srcs.iter().map(|s| s.all as u8).collect();
    // slots (source, j) grouped by miss mask and sorted by t = base - v1val[j]:  [t, v1st | k3 << 38 | all << 40, si | j << 20 | d << 32]
    // mitm_opt: one miss mask at a time, exact allocation; ties in t ordered by (si, j) (total order)
    ctx.mt = Vec::new();
    ctx.mj = Vec::new();
    let mut bym: Vec<Vec<u32>> = ctx.vl.iter().map(|_| Vec::new()).collect();
    for (si, s) in ctx.srcs.iter().enumerate() {
        bym[ctx.cores[s.core as usize].mid].push(si as u32);
    }
    for m in 0..ctx.vl.len() {
        let cnt: usize = bym[m].iter().map(|&si| ctx.srcs[si as usize].n).sum();
        let mut tmp: Vec<[u64; 2]> = Vec::with_capacity(cnt);
        for &si in &bym[m] {
            let si = si as usize;
            let s = &ctx.srcs[si];
            let c = &ctx.cores[s.core as usize];
            assert!(s.n <= 4096 && si < (1 << 20));
            for j in 0..s.n {
                assert!(c.v1st[j] & !(ST38 | 1 << 63 | 7 << 44) == 0);
                tmp.push([s.base - c.v1val[j], si as u64 | (j as u64) << 20]);
            }
        }
        tmp.sort_unstable();
        ctx.mj.push(tmp.iter().map(|x| x[1] as u32).collect());
        let mut t: Vec<u64> = tmp.into_iter().map(|x| x[0]).collect();
        t.shrink_to_fit();
        ctx.mt.push(t);
    }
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
    let h = branch_h();
    let mut v = vec![];
    for n in 2..16000u64 {
        if n != h && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0) {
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
    } else if idx == c.bigi {
        (pi * pi % p * ((c.bsm + p - s) % p) + c.bpim) % p == 0
    } else {
        (pi * pi % p * ((c.sm[idx] as u64 + p - s) % p) + c.pim[idx] as u64) % p == 0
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
    if idx == c.bigi {
        return cond_at(c, zm, idx); // the condition modulo the big prime: exact, u64 arithmetic
    }
    let g = gt();
    let row = c.gi[idx] as usize * g.np;
    let (mut s, mut pi) = (0u32, 1u32);
    if zm & c.bbit != 0 {
        s = c.binv[idx] as u32;
        pi = c.bres[idx] as u32;
    }
    let mut m = zm & !(1u64 << idx) & !c.bbit;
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
    assert!(n1 >= 11 && n1 <= 16 && kl > n1 && kl - n1 <= 28);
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
            let s8: u64 = (0..lp1.len()).filter(|&b| (m >> b) & 1 == 1 && lp1[b] != 2).map(|b| lp1[b] & 7).sum::<u64>() & 7;
            st | pat << 38 | lam << 48 | s8 << 49 | ((m & 1) as u64) << 52
        })
        .collect();
    let (l2val, mut l2st) = subset_sorted_inplace(&lp2.iter().map(|&p| inv62(p)).collect::<Vec<_>>());
    let l2mask: Vec<u32> = l2st.iter().map(|&m| m as u32).collect();
    let ps2: Vec<u64> = lp2.iter().map(|&q| prime_state(q)).collect();
    for x in l2st.iter_mut() {
        *x = {
            let m = *x;
            let mut s8 = 0u64;
            let (mut st, mut par) = (0u64, 0u64);
            let mut mm = m;
            while mm != 0 {
                let i = mm.trailing_zeros() as usize;
                st = sadd(st, ps2[i]);
                s8 += lp2[i] & 7;
                par ^= 1;
                mm &= mm - 1;
            }
            assert!(st <= ST38 && m < (1 << 28));
            st | par << 63 | (s8 & 7) << 38
        };
    }
    let (u2val, u2mask) = subset_sorted(&p2.iter().map(|&p| inv62(p)).collect::<Vec<_>>());
    let u2st: Vec<u64> = u2mask
        .iter()
        .map(|&m| {
            let (st, par) = set_state(&p2, m as u64);
            let s8: u64 = (0..p2.len()).filter(|b| (m >> b) & 1 == 1).map(|b| p2[b] & 7).sum::<u64>() & 7;
            st | par << 63 | s8 << 44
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
    let mut vl: Vec<Vl> = vec![];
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
        let v1ps: Vec<u64> = v1pr.iter().map(|&q| prime_state(q)).collect(); // once per core (a prime >= TAB costs a slow call)
        for j in 0..n {
            v1val[j] = (0..v1pr.len()).filter(|b| (j >> b) & 1 == 1).map(|b| inv62(v1pr[b])).sum();
            let (mut st, mut par) = (0u64, 0u64);
            for b in 0..v1pr.len() {
                if (j >> b) & 1 == 1 {
                    st = sadd(st, v1ps[b]);
                    par ^= 1;
                }
            }
            let s8: u64 = (0..v1pr.len()).filter(|b| (j >> b) & 1 == 1).map(|b| v1pr[b] & 7).sum::<u64>() & 7;
            v1st[j] = st | par << 63 | s8 << 44;
        }
        let full: u64 = if pr.len() == 64 { !0 } else { (1u64 << pr.len()) - 1 };
        let bigs: Vec<usize> = (0..pr.len()).filter(|&i| pr[i] as usize >= TAB).collect();
        assert!(bigs.len() <= 1, "more than one prime >= {}", TAB);
        let bigi = if bigs.is_empty() { usize::MAX } else { bigs[0] };
        // mtcheck: cond_at at the big prime p computes (pi*pi % p) * x with pi, x <= p-1 in u64, and sp_pp computes
        // pi * (q % p) and s + inv with all operands <= p-1: exact iff (p-1)^2 < 2^64, i.e. p < 2^32 suffices.
        // (pow_mod in common.rs works in u128.)  Smaller p: s, pi stay < 2p, products < p^2.
        assert!(bigi == usize::MAX || pr[bigi] < (1u64 << 32), "big prime {} >= 2^32: u64 exact test not overflow-free", pr[bigi.min(pr.len() - 1)]);
        let (mut bsm, mut bpim) = (0u64, 0u64);
        let mut binv = vec![0u16; pr.len()];
        let mut bres = vec![0u16; pr.len()];
        let mut sm = vec![0u64; pr.len()];
        let mut pim = vec![0u64; pr.len()];
        {
            // s_M, P_M at every prime of M, with the global tables (same values as sp_pp, checked on the first cores)
            let g = gt();
            for i in 0..pr.len() {
                let p = pr[i];
                if i == bigi {
                    let (s, pi) = sp_pp(&pr, full, p);
                    bsm = s;
                    bpim = pi;
                    continue;
                }
                let row = g.idx[p as usize] as usize * g.np;
                let (mut s, mut pi) = (0u64, 1u64);
                for k in 0..pr.len() {
                    if k == bigi {
                        let r = pr[k] % p;
                        bres[i] = r as u16;
                        binv[i] = inv_mod_prime(r, p) as u16;
                        s += binv[i] as u64;
                        pi = pi * r % p;
                    } else if k != i {
                        let gk = row + g.idx[pr[k] as usize] as usize;
                        s += g.inv[gk] as u64;
                        pi = pi * g.res[gk] as u64 % p;
                    }
                }
                sm[i] = s % p;
                pim[i] = pi;
                if cores.len() < 50 {
                    assert!((sm[i], pim[i]) == sp_pp(&pr, full, p));
                }
            }
        }
        // H1 (H1_derivation.md): s8m = sum of the odd core primes mod 8, y8 = 5 / prod(odd core primes) = 5 * prod (mod 8)
        let s8m = pr.iter().filter(|&&q| q != 2).map(|&q| q & 7).sum::<u64>() & 7;
        let pim8 = pr.iter().filter(|&&q| q != 2).fold(1u64, |a, &q| a * (q & 7) & 7);
        let y8 = 5 * pim8 & 7;
        let t1 = (s8m + y8 + 6) & 7;
        let i3 = pos(3) as usize;
        let kappa3 = (sm[i3] + pim[i3]) % 3;
        let win = if wins.is_empty() { windows(&pr, lcut) } else { [0; 4] };
        let gi: Vec<u16> = pr.iter().map(|&q| if (q as usize) < TAB { gt().idx[q as usize] } else { u16::MAX }).collect();
        assert!(gi.iter().enumerate().all(|(i, &x)| x != u16::MAX || i == bigi));
        let bbit = if bigi == usize::MAX { 0 } else { 1u64 << bigi };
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
        let mid = match vl.iter().position(|x: &Vl| x.miss == miss) {
            Some(i) => i,
            None => {
                let mut x = Vl { miss, val: vec![], st: vec![], pt: vec![] };
                for pt in 0..u2val.len() {
                    if u2mask[pt] & miss == 0 {
                        x.val.push(u2val[pt]);
                        x.st.push(u2st[pt]);
                        x.pt.push(pt as u16);
                    }
                }
                vl.push(x);
                vl.len() - 1
            }
        };
        let sm: Vec<u16> = sm.iter().map(|&x| x as u16).collect();
        let pim: Vec<u16> = pim.iter().map(|&x| x as u16).collect();
        cores.push(CoreX { id, pr, miss, v1val, v1st, sm, pim, kappa3, pos_l, pos_v1, pos_u2, gi, bigi, bbit, bsm, bpim, binv, bres, sigv: sig_v, fi: 0, t1, mid });
    }
    assert!(srcs.len() < (1 << 20), "MAXSRC: {} sources (cores x windows) in one pass; the record packing allows 2^20 - split the pass", srcs.len());
    if h1_mode() == 2 {
        assert!(cores.iter().all(|c: &CoreX| c.t1 == 2), "H1=2 needs T1 = 2 for every core of the pass (use H1=1)");
    }
    let kmin = srcs.iter().map(|s| s.kmin).min().unwrap();
    let kmax = srcs.iter().map(|s| s.base).max().unwrap();
    let band_lo = match std::env::var("BAND_LO") { Ok(s) => { let b: u64 = s.parse().unwrap(); assert!(b <= kmin && b % (1u64 << BLKW) == 0); b } Err(_) => (kmin >> BLKW) << BLKW }; // gonogo: common block grid across KL
    let nblocks = (((kmax - band_lo) >> BLKW) + 1) as usize;
    // tables of the fast test (mitm_fast): one field per prime 5..31
    let fld = |m: u64, ps: &[(u64, usize)], neg: bool| -> Vec<u64> {
        (0..m).map(|r| ps.iter().map(|&(p, i)| (if neg { (p - r % p) % p } else { r % p }) << FPOS[i]).fold(0, |a, b| a | b)).collect()
    };
    let te_a = fld(MA, &[(5, 0), (7, 1), (11, 2)], false);
    let te_b = fld(MB, &[(13, 3), (17, 4)], false);
    let te_c = fld(MC, &[(19, 5), (23, 6)], false);
    let te_d = fld(MD, &[(29, 7), (31, 8)], false);
    let mut tq_a = fld(MA, &[(5, 0), (7, 1), (11, 2)], true);
    for r in 0..MA {
        tq_a[r as usize] |= (r % 3) << 62;
    }
    let tq_b = fld(MB, &[(13, 3), (17, 4)], true);
    let tq_c = fld(MC, &[(19, 5), (23, 6)], true);
    let tq_d = fld(MD, &[(29, 7), (31, 8)], true);
    let fw = FWD;
    let pm: Vec<u64> = (0..512u64).map(|pat| (0..9).filter(|&i| (pat >> i) & 1 == 0).map(|i| fw[i] << FPOS[i]).fold(0, |a, b| a | b)).collect();
    let mut ctab = [[0u8; 4]; 4];
    for k in 0..3usize {
        for s in 0..3usize {
            ctab[k][s] = (((3 - s) % 3) | ((k + 3 - s) % 3) << 2) as u8;
        }
    }
    assert!(kl - n1 <= 28 && l1val.len() <= 65536 && nv2 <= 15);
    fn pad<const N: usize>(v: Vec<u64>) -> Box<[u64; N]> {
        let mut t = Box::new([0u64; N]);
        t[..v.len()].copy_from_slice(&v);
        t
    }
    let (te_a, te_b, te_c, te_d) = (pad::<2048>(te_a), pad::<256>(te_b), pad::<512>(te_c), pad::<1024>(te_d));
    let (tq_a, tq_b, tq_c, tq_d) = (pad::<2048>(tq_a), pad::<256>(tq_b), pad::<512>(tq_c), pad::<1024>(tq_d));
    let pm = pad::<512>(pm);
    let mut ctx = Ctx { n1, kl, seq, l1val, l1mask, l1tab, l2val, l2st, l2mask, u2val, u2mask, u2st, ok_a, ok_b, ok_c, ok_d, cores, srcs, nslots, band_lo, nblocks, sd: vec![], sall: vec![], te_a, te_b, te_c, te_d, tq_a, tq_b, tq_c, tq_d, pm, ctab, vl, mt: vec![], mj: vec![] };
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
    nexactf: Vec<u64>, // G2: per core file
    nfullf: Vec<u64>,
    hashf: Vec<u64>,
    n8f: Vec<u64>,    // AUDIT: hits that pass the mod-8 predicate
    hash8f: Vec<u64>,
}
static NFILES: AtomicUsize = AtomicUsize::new(1);
fn addf(tot: &mut Stats, s: &Stats) {
    let n = s.hashf.len();
    if tot.hashf.len() < n {
        tot.nexactf.resize(n, 0);
        tot.nfullf.resize(n, 0);
        tot.hashf.resize(n, 0);
        tot.n8f.resize(n, 0);
        tot.hash8f.resize(n, 0);
    }
    for i in 0..n {
        tot.nexactf[i] += s.nexactf[i];
        tot.nfullf[i] += s.nfullf[i];
        tot.hashf[i] ^= s.hashf[i];
        tot.n8f[i] += s.n8f[i];
        tot.hash8f[i] ^= s.hash8f[i];
    }
}
/// H1 predicate, direct form (independent of every table of the join): see H1_derivation.md
fn mod8_ok(c: &CoreX, zm: u64) -> bool {
    assert!(c.pr[0] == 2);
    let mut prod = 1u64;
    for &q in &c.pr {
        if q != 2 {
            prod = prod * (q & 7) & 7;
        }
    }
    let y8 = 5 * prod & 7; // y = 5 / prod (mod 8); prod^-1 = prod
    let mut s = 0u64;
    if zm & 1 == 1 {
        for (i, &q) in c.pr.iter().enumerate() {
            if q != 2 && (zm >> i) & 1 == 0 {
                s += q & 7;
            }
        }
        s += y8;
    } else {
        for (i, &q) in c.pr.iter().enumerate() {
            if (zm >> i) & 1 == 1 {
                s += q & 7;
            }
        }
    }
    s & 7 == 2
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
    let fi = c.fi as usize;
    if st.hashf.len() <= fi {
        let n = fi + 1;
        st.nexactf.resize(n, 0);
        st.nfullf.resize(n, 0);
        st.hashf.resize(n, 0);
        st.n8f.resize(n, 0);
        st.hash8f.resize(n, 0);
    }
    let mx = mix(c.id, zm);
    st.hash ^= mx;
    st.hashf[fi] ^= mx;
    st.nexactf[fi] += 1;
    let m8 = mod8_ok(c, zm);
    if h1_on() {
        assert!(m8, "H1: the join returned a pair that violates the mod-8 predicate (core {} zmask {:016x})", c.id, zm);
    }
    if m8 {
        st.n8f[fi] += 1;
        st.hash8f[fi] ^= mx;
    }
    if s.plant != 0 && zm == s.plant {
        st.planted.push(si as u32);
    }
    if verify(c, zm) == c.pr.len() {
        st.nfull += 1;
        st.nfullf[fi] += 1;
        st.fulls.push((c.id | fi << 40 | (m8 as usize) << 56, zm));
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Join engine (mitm_fast).  Same pairs, same counters and same hash as mitm.rs; different data layout.
//   slab    = 2^43 units (the "coarse slab" of mitm.rs; its 8 "fine slabs" of 2^40 survive only as counters)
//   stretch = 2^34 units; a slab has 512 stretches.  Queries and L elements of a slab are both distributed to their
//             stretch, then each stretch is joined on its own (a few thousand elements, in cache).
//   element = (cell, E, M): cell = offset >> 18 inside the stretch; E = residues s_p(l) for p = 5..31, one field per
//             prime; M = the fields of the primes p not in l.   query = (cell, width in cells, Q), Q = -s_p(v).
//   test of a pair:  cell(l) - cell(q) <= width  and  ((E ^ Q) & M) == 0               [(C1) at 5..31, p not in l]
//             done in two steps as in mitm.rs: fields of 5..23 in the scan ("pre"), fields of 29, 31 on the few
//             pairs that pass; then the exact window and the exact conditions (process), unchanged.
//   The two classes of a query (parity, 3 in l, s_3) are as in mitm.rs.  An L element of stretch g+1 that lies less
//   than DMAX above its start is also given to stretch g (windows are shorter than DMAX).
//   Queries: for each admissible U2 subset u (lists by miss mask) the slots (source, j) are kept sorted by
//   t = base - v1val[j]; the queries of u in a slab are the slots with t - u in the slab, a contiguous run.
const SW: u32 = 34;
const NST: usize = 1 << (CW - SW); // stretches per slab
const SMASK: u64 = (1 << SW) - 1;
const LB: usize = (1 << (SW - BW)) + XB + 2; // buckets of 2^26 per class in a stretch (+ sentinels)
const NKEY: usize = NCL * LB;
const PAD: usize = 4;
const BMW: usize = ((NST + 2) << (SW - BW)) / 64; // words of the coverage bitmap
const M39: u64 = (1 << 39) - 1;
const MABC: u64 = (1 << 29) - 1; // fields of 5, 7, 11, 13, 17, 19, 23
const _: () = assert!(OB == 18 && DMAX == 1 << 30 && SW <= 34 && SW >= 31 && LB <= 512);

struct Tls {
    lptr: Vec<u32>,
    nk: Vec<Vec<u64>>, // per mask and admissible U2 subset: key of its next query (u64::MAX: none)
    ap: Vec<Vec<u32>>, // ... and the index of that slot in ctx.ms[mask]
    qbuf: Vec<Vec<[u64; 2]>>,
    ebuf: Vec<Vec<[u64; 2]>>,
    bm: Vec<u64>,   // mitm_opt: buckets of 2^26 units of the slab that meet the cell range of a query
    cnt: Vec<u32>,
    start: Vec<u32>,
    keo: Vec<u32>,
    ke: Vec<u32>,
    km: Vec<u32>,
    kid: Vec<u64>,
}
fn new_tls(ctx: &Ctx) -> Tls {
    Tls {
        lptr: vec![0; ctx.l1val.len()],
        nk: ctx.vl.iter().map(|v| vec![u64::MAX; v.val.len()]).collect(),
        ap: ctx.vl.iter().map(|v| vec![0; v.val.len()]).collect(),
        qbuf: (0..NST).map(|_| Vec::new()).collect(),
        ebuf: (0..NST).map(|_| Vec::new()).collect(),
        bm: vec![0; BMW],
        cnt: vec![0; NKEY],
        start: vec![0; NKEY],
        keo: Vec::new(),
        ke: Vec::new(),
        km: Vec::new(),
        kid: Vec::new(),
    }
}

/// queries with key in [clo, chi), to the buffer of their stretch
/// record: [Q | cell << 39 | classes << 55,  si | j << 20 | pt << 32 | width << 47 | all << 60]
#[inline(never)]
fn gen_queries(ctx: &Ctx, nk: &mut [Vec<u64>], ap: &mut [Vec<u32>], qbuf: &mut [Vec<[u64; 2]>], clo: u64, chi: u64) {
    for (m, vl) in ctx.vl.iter().enumerate() {
        let sl = &ctx.mt[m][..];
        let sj = &ctx.mj[m][..];
        let nk = &mut nk[m][..];
        let ap = &mut ap[m][..];
        for pos in 0..vl.val.len() {
            if nk[pos] >= chi {
                continue;
            }
            let val = vl.val[pos];
            let kb = val + clo;
            let lim = val + chi;
            let ub = vl.st[pos] & ST38;
            let upar = vl.st[pos] >> 63;
            let s8u = (vl.st[pos] >> 44) & 7;
            let ptw = (vl.pt[pos] as u64) << 32;
            let mut a = ap[pos] as usize;
            while a < sl.len() && sl[a] < lim {
                let t = sl[a];
                let x = sj[a];
                let si = (x & 0xFFFFF) as usize;
                let j = (x >> 20) as usize;
                let s = &ctx.srcs[si];
                let w1 = ctx.cores[s.core as usize].v1st[j] | s.k3 << 38 | (s.all as u64) << 40;
                let w2 = x as u64 | s.d << 32;
                let s8v = ((w1 >> 44) & 7) + s8u;
                let x0 = (2u64.wrapping_sub(s8v) & 7) >> 1;
                let x1 = (ctx.cores[s.core as usize].t1.wrapping_sub(s8v) & 7) >> 1;
                let vst = sadd(w1 & ST38, ub);
                let mu = (w1 >> 63) ^ upar;
                let qa = ctx.tq_a[(vst & 0x7FF) as usize];
                let qv = (qa & M39)
                    | ctx.tq_b[((vst >> 11) & 0xFF) as usize]
                    | ctx.tq_c[((vst >> 19) & 0x1FF) as usize]
                    | ctx.tq_d[((vst >> 28) & 0x3FF) as usize];
                let cls = mu | (ctx.ctab[((w1 >> 38) & 3) as usize][(qa >> 62) as usize] as u64) << 1;
                let off = t - kb;
                let g = (off >> SW) as usize;
                let low = off & SMASK;
                let qo = low >> OB;
                let dq = ((low + (w2 >> 32)) >> OB) - qo;
                qbuf[g].push([qv | qo << 39 | cls << 55 | x0 << 60 | x1 << 62, (w2 & 0xFFFF_FFFF) | ptw | dq << 47 | ((w1 >> 40) & 1) << 60]);
                a += 1;
            }
            ap[pos] = a as u32;
            nk[pos] = if a < sl.len() { sl[a] - val } else { u64::MAX };
        }
    }
}

/// L elements with value in [lo, hi), to the buffer of their stretch (offsets relative to clo)
/// record: [E | i2 << 39,  i1 | cell << 16 | class << 33 | pattern(5..31) << 37]
#[inline(never)]
/// mitm_opt: returns (sink, n), n = the contribution of this call to nL as counted by mitm.rs: the elements of every
/// fine slab f in [fa, fb] in [flo(f), flo(f + 1) + DMAX), i.e. all elements generated (values in [lo, hi)) plus once
/// more those in [B, B + DMAX) for each interior boundary B = flo(fa + 1), ..., flo(fb)
fn gen_elements(ctx: &Ctx, lptr: &mut [u32], ebuf: &mut [Vec<[u64; 2]>], bm: &[u64], clo: u64, lo: u64, hi: u64) -> (u64, u64) {
    let ilo = lo - clo + (1u64 << FW); // interior boundaries: offsets in [ilo, ihi) with offset mod 2^40 < DMAX
    let ihi = hi - clo - DMAX;
    let mut ncnt = 0u64;
    let mut nov = 0u64;
    let l2 = &ctx.l2val[..];
    let l2s = &ctx.l2st[..];
    assert!(bm.len() * 64 > (((NST as u64 + 1) << SW) >> BW) as usize && (hi - lo - DMAX) % (1u64 << FW) == 0);
    let l2n = l2.len();
    let n1 = ctx.l1val.len();
    let mut sink = 0u64;
    const AHEAD: usize = 6;
    let h1 = h1_on();
    let h1m = h1_mode();
    let touch = hi - lo > (1u64 << CW); // only when the call covers a whole slab (dense blocks)
    for i1 in 0..n1 {
        let a = ctx.l1val[i1];
        if a >= hi {
            break;
        }
        if touch && i1 + AHEAD < n1 {
            // touch the part of L2 that l1[i1 + AHEAD] will read (memory latency only; the value is not used)
            let pp = lptr[i1 + AHEAD] as usize;
            for k in [0usize, 4, 8, 12, 16] {
                if pp + k < l2n {
                    sink = sink.wrapping_add(l2[pp + k]);
                }
            }
        }
        let mut p = lptr[i1] as usize;
        if a < lo {
            // first index with l1 + l2 >= lo: galloping search from the previous position (short when the calls are
            // consecutive, logarithmic when fine slabs without queries were skipped)
            let need = lo - a;
            if p < l2n && l2[p] < need {
                let mut below = p; // l2[below] < need
                let mut step = 1usize;
                while below + step < l2n && l2[below + step] < need {
                    below += step;
                    step *= 2;
                }
                let top = (below + step).min(l2n);
                p = below + 1 + l2[below + 1..top].partition_point(|&v| v < need);
            }
        }
        let lim = hi - a;
        // the pointer kept for the next call: first index with l1 + l2 >= hi - DMAX (every later call starts there or above)
        let limn = (hi - DMAX).saturating_sub(a);
        let mut pn = p;
        let t1v = ctx.l1tab[i1];
        let hi1 = i1 as u64 | ((t1v >> 39) & 0x1FF) << 37; // i1, and the pattern of 5..31 in l1
        let ab = a.wrapping_sub(clo);
        let mut q = p;
        while q < l2n {
            let v = l2[q];
            if v >= lim {
                break;
            }
            let off = ab.wrapping_add(v);
            // mitm_opt: count every element (nL as before); build the record only if its bucket of 2^26 units meets the
            // cell range of some query of the slab (an element outside every such range is in no window: it cannot
            // count in win, pre, exact or full)
            let g = (off >> SW) as usize;
            let low = off & SMASK;
            nov += (((off & ((1u64 << FW) - 1)) < DMAX) & (off >= ilo) & (off < ihi)) as u64;
            let bi = (off >> BW) as usize;
            pn += (v < limn) as usize;
            q += 1;
            if (bm[bi >> 6] >> (bi & 63)) & 1 == 0 {
                continue;
            }
            let q = q - 1;
            let s2 = l2s[q];
            let (zl, pat, lm) = lstate(t1v, s2);
            let cl = elem_class(zl, pat, lm) as u64;
            let ex: u64 = if h1 { ((((t1v >> 49) & 7) + ((s2 >> 38) & 7)) & 7) >> 1 | if h1m == 1 { ((t1v >> 52) & 1) << 2 } else { 0 } } else { 0 };
            let ev = ctx.te_a[(zl & 0x7FF) as usize]
                | ctx.te_b[((zl >> 11) & 0xFF) as usize]
                | ctx.te_c[((zl >> 19) & 0x1FF) as usize]
                | ctx.te_d[((zl >> 28) & 0x3FF) as usize];
            let r0 = ev | ((q as u64) & 0x1FF_FFFF) << 39;
            let r1 = hi1 | (low >> OB) << 16 | cl << 33 | ((q as u64) >> 25) << 46 | ex << 49;
            if g < NST {
                ebuf[g].push([r0, r1]);
            }
            if low < DMAX && g >= 1 {
                ebuf[g - 1].push([r0, r1 + (1u64 << (SW - OB + 16))]);
            }
        }
        ncnt += (q - p) as u64;
        lptr[i1] = pn as u32;
    }
    (sink, ncnt + nov)
}

/// the elements of one stretch by class and bucket: cell, E and M (fields of 5..23), and
/// kid = i1 | i2 << 16 | E(29, 31) << 41 | M(29, 31) << 51
#[inline(never)]
fn build_stretch(ctx: &Ctx, eb: &[[u64; 2]], tl_cnt: &mut [u32], start: &mut [u32], keo: &mut Vec<u32>, ke: &mut Vec<u32>, km: &mut Vec<u32>, kid: &mut Vec<u64>) {
    for x in tl_cnt.iter_mut() {
        *x = 0;
    }
    for r in eb {
        let k = (((r[1] >> 33) & 15) as usize + 12 * ((r[1] >> 49) & 7) as usize) * LB + ((r[1] >> 24) & 0x1FF) as usize;
        tl_cnt[k] += 1;
    }
    let ncl = match h1_mode() { 0 => 12, 1 => NCL, _ => 48 };
    let tot = eb.len() + ncl * PAD + PAD;
    if keo.len() < tot {
        keo.resize(tot, 0);
        ke.resize(tot, 0);
        km.resize(tot, 0);
        kid.resize(tot, 0);
    }
    let mut pos = 0u32;
    for cl in 0..ncl {
        for b in 0..LB {
            let k = cl * LB + b;
            let n = tl_cnt[k];
            start[k] = pos;
            tl_cnt[k] = pos;
            pos += n;
        }
        for _ in 0..PAD {
            keo[pos as usize] = u32::MAX; // never in a window
            ke[pos as usize] = 0;
            km[pos as usize] = 0;
            pos += 1;
        }
    }
    for _ in 0..PAD {
        keo[pos as usize] = u32::MAX;
        ke[pos as usize] = 0;
        km[pos as usize] = 0;
        pos += 1;
    }
    assert!(pos as usize == tot);
    for r in eb {
        let eo = ((r[1] >> 16) & 0x1FFFF) as u32;
        let k = (((r[1] >> 33) & 15) as usize + 12 * ((r[1] >> 49) & 7) as usize) * LB + (eo >> 8) as usize;
        let p = tl_cnt[k] as usize;
        tl_cnt[k] += 1;
        let e = r[0] & M39;
        let m = ctx.pm[((r[1] >> 37) & 0x1FF) as usize];
        keo[p] = eo;
        ke[p] = (e & MABC) as u32;
        km[p] = (m & MABC) as u32;
        kid[p] = (r[1] & 0xFFFF) | ((r[0] >> 39) | ((r[1] >> 46) & 7) << 25) << 16 | ((e >> 29) & 0x3FF) << 44 | ((m >> 29) & 0x3FF) << 54;
    }
}

/// a pair that passed the scan: fields of 29, 31, then the exact tests
#[cold]
#[inline(never)]
fn hit(ctx: &Ctx, w0: u64, w1: u64, id: u64, st: &mut Stats) {
    let all = (w1 >> 60) & 1 == 1;
    if all || (((id >> 44) ^ (w0 >> 29)) & (id >> 54) & 0x3FF) == 0 {
        let si = (w1 & 0xFFFFF) as usize;
        let j = ((w1 >> 20) & 0xFFF) as usize;
        let pt = ((w1 >> 32) & 0x7FFF) as usize;
        process(ctx, si, (id & 0xFFFF) as usize, ((id >> 16) & 0xFFF_FFFF) as usize, j, pt, st);
    }
}

/// all queries of a stretch against its elements; returns (win, pre) as counted by mitm.rs
#[cfg(target_arch = "aarch64")]
#[inline(never)]
fn lookup_stretch(ctx: &Ctx, qb: &[[u64; 2]], keo: &[u32], ke: &[u32], km: &[u32], kid: &[u64], start: &[u32], st: &mut Stats) -> (u64, u64) {
    use std::arch::aarch64::*;
    let n = keo.len().min(ke.len()).min(km.len()).min(kid.len());
    let start: &[u32; NKEY] = start.try_into().unwrap();
    unsafe {
        let mut awin = vdupq_n_u32(0);
        let mut apre = vdupq_n_u32(0);
        let (mut nwin, mut npre) = (0u64, 0u64);
        for (qi, r) in qb.iter().enumerate() {
            let (w0, w1) = (r[0], r[1]);
            let qo = ((w0 >> 39) & 0xFFFF) as u32;
            let c5 = (w0 >> 55) as usize & 31;
            let dq = ((w1 >> 47) & 0x1FFF) as u32;
            let keep = (((w1 >> 60) & 1) as u32).wrapping_sub(1); // 0 for an unfiltered source, else all ones
            let b0 = (qo >> 8) as usize;
            let b1 = ((qo + dq) >> 8) as usize;
            let mu = c5 & 1;
            let vq = vdupq_n_u32((w0 & MABC) as u32);
            let vqo = vdupq_n_u32(qo);
            let vdq = vdupq_n_u32(dq);
            let vkeep = vdupq_n_u32(keep);
            let (cls4, np4) = probe_classes(w0, c5, mu, h1_on());
            for &cl in &cls4[..np4] {
                let mut idx = start[(cl * LB + b0) % NKEY] as usize;
                let end = start[(cl * LB + b1 + 1) % NKEY] as usize;
                loop {
                    assert!(idx + PAD <= n);
                    let eo = vld1q_u32(keo.as_ptr().add(idx));
                    let e = vld1q_u32(ke.as_ptr().add(idx));
                    let m = vld1q_u32(km.as_ptr().add(idx));
                    let inw = vcleq_u32(vsubq_u32(eo, vqo), vdq);
                    let x = vandq_u32(vandq_u32(veorq_u32(e, vq), m), vkeep);
                    let pre = vandq_u32(inw, vceqzq_u32(x));
                    awin = vsubq_u32(awin, inw);
                    apre = vsubq_u32(apre, pre);
                    if vmaxvq_u32(pre) != 0 {
                        let mut bits = [0u32; PAD];
                        vst1q_u32(bits.as_mut_ptr(), pre);
                        for k in 0..PAD {
                            if bits[k] != 0 {
                                hit(ctx, w0, w1, kid[idx + k], st);
                            }
                        }
                    }
                    idx += PAD;
                    if idx >= end {
                        break;
                    }
                }
            }
            if qi & 0xFFFF == 0xFFFF {
                nwin += vaddlvq_u32(awin);
                npre += vaddlvq_u32(apre);
                awin = vdupq_n_u32(0);
                apre = vdupq_n_u32(0);
            }
        }
        (nwin + vaddlvq_u32(awin), npre + vaddlvq_u32(apre))
    }
}
#[cfg(not(target_arch = "aarch64"))]
#[inline(never)]
fn lookup_stretch(ctx: &Ctx, qb: &[[u64; 2]], keo: &[u32], ke: &[u32], km: &[u32], kid: &[u64], start: &[u32], st: &mut Stats) -> (u64, u64) {
    let (mut nwin, mut npre) = (0u64, 0u64);
    for r in qb {
        let (w0, w1) = (r[0], r[1]);
        let q32 = (w0 & MABC) as u32;
        let qo = ((w0 >> 39) & 0xFFFF) as u32;
        let c5 = (w0 >> 55) as usize & 31;
        let dq = ((w1 >> 47) & 0x1FFF) as u32;
        let keep = (((w1 >> 60) & 1) as u32).wrapping_sub(1);
        let b0 = (qo >> 8) as usize;
        let b1 = ((qo + dq) >> 8) as usize;
        let mu = c5 & 1;
        let (cls4, np4) = probe_classes(w0, c5, mu, h1_on());
            for &cl in &cls4[..np4] {
            let mut idx = start[cl * LB + b0] as usize;
            let end = start[cl * LB + b1 + 1] as usize;
            loop {
                for k in 0..PAD {
                    let inw = keo[idx + k].wrapping_sub(qo) <= dq;
                    let pre = inw && ((ke[idx + k] ^ q32) & km[idx + k] & keep) == 0;
                    nwin += inw as u64;
                    npre += pre as u64;
                    if pre {
                        hit(ctx, w0, w1, kid[idx + k], st);
                    }
                }
                idx += PAD;
                if idx >= end {
                    break;
                }
            }
        }
    }
    (nwin, npre)
}

fn process_block(ctx: &Ctx, bi: usize, tl: &mut Tls) -> Stats {
    let mut st = Stats::default();
    let blo = ctx.band_lo + ((bi as u64) << BLKW);
    for i1 in 0..ctx.l1val.len() {
        let a = ctx.l1val[i1];
        tl.lptr[i1] = if a >= blo { 0 } else { ctx.l2val.partition_point(|&v| v < blo - a) as u32 };
    }
    // queries of the block: (slot, u) with key = t(slot) - u in [blo, bhi).  For each admissible u (by mask), the slots
    // are taken in increasing t, i.e. in increasing key; ap / nk hold the position reached.
    for (m, vl) in ctx.vl.iter().enumerate() {
        let sl = &ctx.mt[m];
        for pos in 0..vl.val.len() {
            let a = sl.partition_point(|&r| r < vl.val[pos] + blo);
            tl.ap[m][pos] = a as u32;
            tl.nk[m][pos] = if a < sl.len() { sl[a] - vl.val[pos] } else { u64::MAX };
        }
    }
    let mut sink = 0u64;
    for cs in 0..(1usize << (BLKW - CW)) {
        let clo = blo + ((cs as u64) << CW);
        let chi = clo + (1u64 << CW);
        // ---- queries of all sources with key in [clo, chi), by stretch
        let t0 = Instant::now();
        for q in tl.qbuf.iter_mut() {
            q.clear();
        }
        gen_queries(ctx, &mut tl.nk, &mut tl.ap, &mut tl.qbuf, clo, chi);
        let mut nqf = [0u64; CF];
        for g in 0..NST {
            nqf[g >> (FW - SW)] += tl.qbuf[g].len() as u64;
        }
        st.tq += t0.elapsed().as_secs_f64();
        let nq: u64 = nqf.iter().sum();
        if nq == 0 {
            continue;
        }
        st.nq += nq;
        st.slabs += nqf.iter().filter(|&&x| x > 0).count() as u64;
        // ---- L elements of the fine slabs that have queries (each: 2^40 units plus DMAX)
        let t1 = Instant::now();
        for e in tl.ebuf.iter_mut() {
            e.clear();
        }
        // mitm_opt: coverage bitmap of the slab (slab cells g << 16 | qo .. + dq of every query, in buckets of 2^26)
        for x in tl.bm.iter_mut() {
            *x = 0;
        }
        for g in 0..NST {
            for r in &tl.qbuf[g] {
                let qo = (r[0] >> 39) & 0xFFFF;
                let dq = (r[1] >> 47) & 0x1FFF;
                let c0 = ((g as u64) << (SW - OB)) + qo;
                let b0 = (c0 >> (BW - OB)) as usize;
                let b1 = (((c0 + dq) >> (BW - OB)) as usize).min(BMW * 64 - 1);
                for b in b0..=b1 {
                    tl.bm[b >> 6] |= 1u64 << (b & 63);
                }
            }
        }
        // one call per maximal run fa..fb of consecutive fine slabs with queries: values in [flo(fa), flo(fb + 1) + DMAX)
        let mut fa = 0;
        while fa < CF {
            if nqf[fa] == 0 {
                fa += 1;
                continue;
            }
            let mut fb = fa;
            while fb + 1 < CF && nqf[fb + 1] > 0 {
                fb += 1;
            }
            let lo = clo + ((fa as u64) << FW);
            let hi = clo + ((fb as u64 + 1) << FW) + DMAX;
            let (sk, n) = gen_elements(ctx, &mut tl.lptr, &mut tl.ebuf, &tl.bm, clo, lo, hi);
            sink ^= sk;
            st.nl += n;
            fa = fb + 2; // fine slab fb + 1 has no query
        }
        st.tl += t1.elapsed().as_secs_f64();
        for g in 0..NST {
            if tl.qbuf[g].is_empty() {
                continue;
            }
            let t1 = Instant::now();
            build_stretch(ctx, &tl.ebuf[g], &mut tl.cnt, &mut tl.start, &mut tl.keo, &mut tl.ke, &mut tl.km, &mut tl.kid);
            let t2 = Instant::now();
            st.tl += (t2 - t1).as_secs_f64();
            let (nwin, npre) = lookup_stretch(ctx, &tl.qbuf[g], &tl.keo, &tl.ke, &tl.km, &tl.kid, &tl.start, &mut st);
            st.nwin += nwin;
            st.npre += npre;
            st.tk += t2.elapsed().as_secs_f64();
        }
    }
    std::hint::black_box(sink);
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
                        for ff in 0..s.hashf.len() {
                            println!("BF {} {} exact {} full {} hash {:016x}", bi, ff, s.nexactf[ff], s.nfullf[ff], s.hashf[ff]);
                            if audit_on() {
                                println!("BF8 {} {} n8 {} hash8 {:016x}", bi, ff, s.n8f[ff], s.hash8f[ff]);
                            }
                        }
                        for &(id, zm) in &s.fulls {
                            let (cid, fi, m8) = (id & ((1usize << 40) - 1), (id >> 40) & 0xFFFF, id >> 56);
                            let ex = if audit_on() { format!(" m8 {}", m8) } else { String::new() };
                            if NFILES.load(Ordering::SeqCst) > 1 {
                                println!("FULL file {} core {} zmask {:016x}{}", fi, cid, zm, ex);
                            } else {
                                println!("FULL core {} zmask {:016x}{}", cid, zm, ex);
                            }
                        }
                        println!("ENDBLK {}", bi); // checkpoint marker: BLOCK, BF and FULL lines of the block are complete
                        tot.nl += s.nl;
                        tot.nq += s.nq;
                        tot.nwin += s.nwin;
                        tot.npre += s.npre;
                        tot.nexact += s.nexact;
                        tot.nfull += s.nfull;
                        tot.hash ^= s.hash;
                        addf(&mut tot, &s);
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
        addf(&mut tot, &s);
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
    let (mut bad2, mut nfield, mut fpass) = (0u64, 0u64, 0u64);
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
        // mitm_fast: the same verdict from the fields (E, M, Q) and the class table, and every field on its own
        {
            let ev = ctx.te_a[(zl & 0x7FF) as usize] | ctx.te_b[((zl >> 11) & 0xFF) as usize] | ctx.te_c[((zl >> 19) & 0x1FF) as usize] | ctx.te_d[((zl >> 28) & 0x3FF) as usize];
            let mv = ctx.pm[((pat >> 1) & 0x1FF) as usize];
            let qa = ctx.tq_a[(vst & 0x7FF) as usize];
            let qv = (qa & M39) | ctx.tq_b[((vst >> 11) & 0xFF) as usize] | ctx.tq_c[((vst >> 19) & 0x1FF) as usize] | ctx.tq_d[((vst >> 28) & 0x3FF) as usize];
            let ct = ctx.ctab[c.kappa3 as usize][(qa >> 62) as usize] as usize;
            let qc2 = [mu as usize | (ct & 3) << 2, mu as usize | 2 | ((ct >> 2) & 3) << 2];
            let fast2 = (ecl == qc2[0] || ecl == qc2[1]) && ((ev ^ qv) & mv) == 0;
            if fast2 != direct || qc2 != qc {
                bad2 += 1;
            }
            for (i, &p) in SMALL[1..].iter().enumerate() {
                let idx = c.pr.iter().position(|&q| q == p).unwrap();
                let fok = ((ev ^ qv) & mv & (FWD[i] << FPOS[i])) == 0;
                let want = (zm >> idx) & 1 == 1 || cond_at(c, zm, idx);
                nfield += 1;
                fpass += fok as u64;
                if fok != want {
                    bad2 += 1;
                }
            }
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
    println!("PFTEST2 (fields of mitm_fast) field tests {} passing {} mismatches {}  {}", nfield, fpass, bad2, if bad2 == 0 { "PASS" } else { "FAIL" });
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

fn select(file: &str, seq: &[u64], kl: usize, excl: usize) -> (Vec<(usize, Vec<u64>, Vec<(u64, u64, bool)>)>, usize, Vec<u16>) {
    // G2: FILE may be a comma list; ids stay LOCAL to the file (so the per-file hash equals the hash of a single-file run), fis[k] = file of raw[k]
    let files: Vec<&str> = file.split(',').collect();
    assert!(files.len() < 60000);
    let (mut raw, mut fis, mut total) = (vec![], vec![], 0usize);
    for (fi, fl) in files.iter().enumerate() {
        let cores = load_cores_h(fl, branch_h());
        let n = cores.len();
        total += n;
        let mut nsel = 0usize;
        for c in cores {
            let has = |k: usize| seq[..k].iter().all(|p| c.pr.contains(p));
            if has(kl) && !(excl > 0 && has(excl)) {
                raw.push((c.id, c.pr, vec![]));
                fis.push(fi as u16);
                nsel += 1;
            }
        }
        eprintln!("FILEINFO {} {} cores {} selected {}", fi, fl, n, nsel);
        assert!(!(envflag("REQUIRE_ALL") && nsel != n), "REQUIRE_ALL: file {} has {} of {} cores selected", fl, nsel, n);
    }
    NFILES.store(files.len(), Ordering::SeqCst);
    (raw, total, fis)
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
                                if h1_on() && !mod8_ok(c, zm) {
                                    continue; // H1 class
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
        "ct" => {
            // ct FILE KL NRAND: every core: s_M, P_M equal sp_pp at every prime (big one included); NRAND random masks per core
            // (and every mask with the big prime toggled): cond_fast == cond_at at all primes
            let vkl: usize = a[3].parse().unwrap();
            let nr: usize = a[4].parse().unwrap();
            let (raw, _, _) = select(&a[2], &seq, vkl, 0);
            let ctx = build(seq.clone(), 16, vkl, 15.min(60 - vkl), raw, 1_000_000_000_000);
            let mut rng = Rng(0xC0FF_EE12_3456_789B);
            let (mut nc, mut nb, mut chk, mut ntrue) = (0usize, 0usize, 0u64, 0u64);
            for c in &ctx.cores {
                nc += 1;
                let full: u64 = (1u64 << c.pr.len()) - 1;
                for i in 0..c.pr.len() {
                    let v = if i == c.bigi { (c.bsm, c.bpim) } else { (c.sm[i] as u64, c.pim[i] as u64) };
                    assert!(v == sp_pp(&c.pr, full, c.pr[i]), "sm/pim at {}", c.pr[i]);
                }
                if c.bigi != usize::MAX {
                    nb += 1;
                }
                for _ in 0..nr {
                    let z0 = rng.next() & full;
                    for zm in [z0, z0 ^ c.bbit] {
                        for i in 0..c.pr.len() {
                            let f = cond_fast(c, zm, i);
                            assert!(f == cond_at(c, zm, i), "cond differs: core {} prime {}", c.id, c.pr[i]);
                            chk += 1;
                            ntrue += f as u64;
                        }
                    }
                }
            }
            println!("CT OK cores {} with a big prime {} comparisons {} (true {})", nc, nb, chk, ntrue);
        }
        "vt" => {
            // per-prime verdicts for random Z on real cores, to be recomputed in GP from the definitions
            let vkl: usize = a[3].parse().unwrap();
            let (raw, _, _) = select(&a[2], &seq, vkl, 0);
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
            let cores = load_cores_h(&a[2], branch_h());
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
            let (raw, total, fis) = select(&a[2], &seq, kl, excl);
            let nsel = raw.len();
            let nplant: usize = if a[1] == "run" && a.len() > 9 { a[9].parse().unwrap() } else { 0 };
            let flavor: u32 = if a.len() > 11 { match a[11].as_str() { "wide" => 1, "edge" => 2, _ => panic!("flavor") } } else { 0 };
            // flavor 0: window of 8192 units centred on the planted pair (as mitm.rs)
            // flavor 1 (wide): window of full width DMAX - 1, the planted element anywhere in it
            // flavor 2 (edge): full width, the query just below a slab boundary (or the end of the block), the element above it
            let pf: bool = a.len() > 10 && a[10] == "pf"; // planted pairs that pass the fast filter, searched with the filter ON
            let t0 = Instant::now();
            let nv2 = 15.min(60 - kl);
            let mut ctx = build(seq.clone(), 16, kl, nv2, raw, lcut);
            for (c, &f) in ctx.cores.iter_mut().zip(fis.iter()) {
                c.fi = f;
            }
            if nplant > 0 {
                // planted pairs: random Z of real cores whose L-part falls in block B0; a tiny unfiltered window around sigma(Z)
                let b0: usize = a[7].parse().unwrap();
                let blo = ctx.band_lo + ((b0 as u64) << BLKW);
                let mut add: Vec<Src> = vec![];
                let mut nslots = ctx.nslots;
                let tmp = &ctx;
                let mut rng = Rng(0xABCD_EF01_2345_6789);
                let mut k = 0;
                let mut pend: Option<(usize, usize, u64)> = None;
                let mut ptry = 0u32;
                while k < nplant {
                    let ci = (rng.next() % tmp.cores.len().min(5000) as u64) as usize;
                    let c = &tmp.cores[ci];
                    // one tenth of the plants have an empty L2 part (i2 = 0)
                    let mut r: u64 = 4096;
                    let (i1, i2) = if flavor == 2 {
                        // an element less than 2^29 above a slab boundary bd; kept until a plant is made from it
                        while pend.is_none() {
                            let bd = blo + ((1 + rng.next() % 1024) << CW);
                            let i1 = (rng.next() % tmp.l1val.len() as u64) as usize;
                            let target = bd + rng.next() % (1u64 << 29);
                            if target < tmp.l1val[i1] {
                                continue;
                            }
                            let i2 = tmp.l2val.partition_point(|&v| v < target - tmp.l1val[i1]);
                            if i2 >= tmp.l2val.len() {
                                continue;
                            }
                            let lv = tmp.l1val[i1] + tmp.l2val[i2];
                            if lv < bd || lv >= bd + (1u64 << 29) {
                                continue;
                            }
                            pend = Some((i1, i2, lv - bd + 1 + rng.next() % (1u64 << 20)));
                        }
                        let (i1, i2, rr) = pend.unwrap();
                        r = rr;
                        ptry += 1;
                        if ptry > 4000 {
                            // this element has too many small primes outside l for a filtered plant: take another
                            pend = None;
                            ptry = 0;
                            continue;
                        }
                        (i1, i2)
                    } else if k < nplant / 10 {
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
                    if flavor == 1 {
                        r = rng.next() % DMAX;
                    }
                    if flavor != 2 && (key < blo + r || key >= blo + (1u64 << BLKW)) {
                        continue; // the query (key - r) and the element must lie in the block
                    }
                    if flavor == 0 && (key < blo + 4096 || key >= blo + (1u64 << BLKW)) {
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
                    if h1_on() && !mod8_ok(c, zm) {
                        continue; // class-correct plants (H1)
                    }
                    let n = c.v1val.len();
                    if pf && !c.pr.iter().enumerate().all(|(idx, &p)| !(p == 3 || (SMALL.contains(&p) && (zm >> idx) & 1 == 0)) || cond_at(c, zm, idx)) {
                        continue;
                    }
                    let dd = if flavor == 0 { 8192 } else { DMAX - 1 };
                    add.push(Src { core: ci as u32, base: x - r, d: dd, off: nslots, n, all: !pf, plant: zm, kmin: x - r - c.sigv, k3: c.kappa3 });
                    nslots += n;
                    pend = None;
                    ptry = 0;
                    k += 1;
                }
                ctx.srcs.extend(add);
                ctx.nslots = nslots;
                fin(&mut ctx);
                assert!(ctx.srcs.len() < (1 << 20));
            }
            {
                let nc = ctx.cores.len();
                let lb = ctx.l2val.len() * (8 + 8 + 4) + ctx.l1val.len() * 24;
                let cb: usize = ctx.cores.iter().map(|c| c.v1val.len() * 16 + c.pr.len() * 14 + 300).sum();
                let sb = ctx.nslots * 12 + ctx.srcs.len() * 72;
                println!("MEM model bytes: list {} cores {} ({} cores) slots+sources {} total {:.2} GB  H1 {} files {}", lb, cb, nc, sb, (lb + cb + sb) as f64 / 1e9, h1_on(), NFILES.load(Ordering::SeqCst));
            }
            let nsub: usize = ctx.srcs.len();
            let maxn = ctx.srcs.iter().map(|s| s.n).max().unwrap();
            println!(
                "cores in file (h={}) {}  selected (contain first {} of SEQ, excl {}) {}  sources {} slots {} max slots/source {}  blocks {}  band_lo {}  build {:.1}s",
                branch_h(), total, kl, excl, nsel, nsub, ctx.nslots, maxn, ctx.nblocks, ctx.band_lo, t0.elapsed().as_secs_f64()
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
            for ff in 0..tot.hashf.len() {
                println!("DONEF file {} exact {} full {} hash {:016x}{}", ff, tot.nexactf[ff], tot.nfullf[ff], tot.hashf[ff], if audit_on() { format!(" n8 {} hash8 {:016x}", tot.n8f[ff], tot.hash8f[ff]) } else { String::new() });
            }
            if nplant > 0 {
                let mut found = tot.planted.clone();
                found.sort_unstable();
                found.dedup();
                println!("PLANT found {} of {} (filter {}, flavor {})", found.len(), nplant, if pf { "ON" } else { "off" }, flavor);
            }
        }
        _ => panic!("mode"),
    }
}
/// classes probed by a query: 2 without H1; with H1 (3 in l or not) x (2 in l or not), the sigma8 part fixed by the query (H1_derivation.md)
#[inline(always)]
fn probe_classes(w0: u64, c5: usize, mu: usize, h1: bool) -> ([usize; 4], usize) {
    let a = mu | ((c5 >> 1) & 3) << 2;
    let b = mu | 2 | ((c5 >> 3) & 3) << 2;
    if !h1 {
        return ([a, b, 0, 0], 2);
    }
    let x0 = ((w0 >> 60) & 3) as usize;
    if h1_mode() == 2 {
        return ([a + 12 * x0, b + 12 * x0, 0, 0], 2);
    }
    let x1 = (((w0 >> 62) & 3) as usize) | 4;
    ([a + 12 * x0, b + 12 * x0, a + 12 * x1, b + 12 * x1], 4)
}
