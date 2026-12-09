// l61.rs : level 61 of Erdos #307 (|U| = 61), census and bounded-height exclusion.
//
// Notation: U = W + {u, v}, W = the 59 smallest primes of the support, u < v the two largest.
// Necessary conditions used (none depends on the split U = P + Q):
//   (M)  sum_{p in U} 1/p > 2                       (mass; AM-GM, strict)
//   (L)  (N/l | l) = +1 for every odd l in U, N = prod U   (N' = A^2 + B^2 mod l)
// Arithmetic: 1/p is represented by floor(2^100/p); a sum of k <= 61 such terms is below the true sum by
// less than k units. Every mass test is applied with a slack of 64 units in the direction that KEEPS a set,
// so the enumerated family is a superset of the true one (keeping too much is harmless).
// (L) is exact: quadratic characters by table lookup, final check by Euler's criterion in integers.
//
// modes:
//   census X            : counts of supercritical 59-sets, of single-tail 60-cores by least omitted prime, etc.
//   count  X            : number of W (leaves) and of (W,u) probes for the bounded search with max(U) <= X
//   search X sh nsh [start] : bounded search, leaves with (index mod nsh) == sh, skipping indices < start
//   naive  X            : same enumeration by direct double loop (validation of the hash join, small X only)
use std::env;
use std::time::Instant;

const SB: u32 = 100;
const SLACK: u128 = 64;
const NONE: usize = usize::MAX;
const PRE: usize = 6000;
const TARGET: usize = 59;
const KEYMASK: u128 = 0xFFFFF; // coordinates 1..=20 : odd primes 3..73

struct D {
    np: usize,
    p: Vec<u32>,
    w: Vec<u128>,
    pre: Vec<u128>,
    two: u128,
    eps7: u128,
    r: Vec<u128>,
    off: Vec<u32>,
    tr: Vec<u128>,
    tidx: Vec<u32>,
    low: usize,
    loff: Vec<u32>,
    lr: Vec<u128>,
    lidx: Vec<u32>,
    mode: u8,
    sh: u64,
    nsh: u64,
    start: u64,
}

struct St {
    leaves: u64,
    done: u64,
    nsup: u64,
    probes: u64,
    keyhits: u64,
    f128: u64,
    full: u64,
    nsupports: u128,
    maxidx: usize,
    stack: Vec<u32>,
    t0: Instant,
    last: f64,
    // census
    n59: u64,
    amb: u64,
    n60: Vec<u64>,
    near: Vec<u64>,
    h59: Vec<u64>,
    unb: u64,
    ming: u128,
    minh59: usize,
}

fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut r: u64 = 1;
    b %= m;
    while e > 0 {
        if e & 1 == 1 { r = ((r as u128 * b as u128) % m as u128) as u64; }
        b = ((b as u128 * b as u128) % m as u128) as u64;
        e >>= 1;
    }
    r
}

// exact check of (L) on a full support, independent of the bit tables
fn full_check(list: &[u64]) -> (bool, usize) {
    let mut bad = 0usize;
    for &l in list {
        if l == 2 { continue; }
        let mut prod: u64 = 1;
        for &x in list { if x != l { prod = ((prod as u128 * (x % l) as u128) % l as u128) as u64; } }
        if powmod(prod, (l - 1) / 2, l) != 1 { bad += 1; }
    }
    (bad == 0, bad)
}

fn pp(w: &[u128], thr: u128) -> usize { w.partition_point(|&x| x > thr) }

fn survivor(d: &D, st: &mut St, u: usize, v: usize) {
    let mut list: Vec<u64> = st.stack.iter().map(|&i| d.p[i as usize] as u64).collect();
    list.push(d.p[u] as u64);
    list.push(d.p[v] as u64);
    let (ok, bad) = full_check(&list);
    if ok { st.full += 1; }
    println!("F128 full={} bad={} U={:?}", ok as u8, bad, list);
}

const LOWN: usize = 8192;   // primes of index < LOWN (below 84,000) have a second, cache-resident table
const LKEY: usize = 0x3FFF;  // keyed by coordinates 1..=14

// Supercritical W (mass imposes nothing on u, v): join the table with itself bucket by bucket.
// A pair (u, v) passes the 20 forced coordinates iff key(u) ^ key(v) = key(syn); buckets are contiguous in
// the key-sorted table, so both streams are read almost sequentially.
fn sup_join(d: &D, st: &mut St, i: usize, syn: u128, mask: u128) {
    let kap = ((syn >> 1) & KEYMASK) as usize;
    let nk = (KEYMASK as usize) + 1;
    let iu = i as u32;
    for b in 0..nk {
        let b2 = b ^ kap;
        if b2 < b { continue; }
        let (a0, a1) = (d.off[b] as usize, d.off[b + 1] as usize);
        if a0 == a1 { continue; }
        let (c0, c1) = (d.off[b2] as usize, d.off[b2 + 1] as usize);
        for e1 in a0..a1 {
            let i1 = d.tidx[e1];
            if i1 < iu { continue; }
            let x = d.tr[e1] ^ syn;
            let cs = if b2 == b { e1 + 1 } else { c0 };
            for e2 in cs..c1 {
                let i2 = d.tidx[e2];
                if i2 < iu { continue; }
                st.keyhits += 1;
                if ((x ^ d.tr[e2]) & mask) == 0 {
                    st.f128 += 1;
                    let (u, v) = if i1 < i2 { (i1 as usize, i2 as usize) } else { (i2 as usize, i1 as usize) };
                    survivor(d, st, u, v);
                }
            }
        }
    }
}

// One W in search mode. Subcritical W: for each u, the admissible v form an initial range of the primes above u;
// if the range ends below index LOWN it is looked up in the small table, otherwise in the full key-sorted table.
fn search_leaf(d: &D, st: &mut St, i: usize, sup: bool, g: u128, syn: u128, mask: u128) {
    let np = d.np;
    if sup { st.probes += (np - i) as u64; sup_join(d, st, i, syn, mask); return; }
    let mut u = i;
    while u < np {
        let wu = d.w[u];
        let wn = if u + 1 < np { d.w[u + 1] } else { 0 };
        if wu + wn <= g { break; }
        let need = if wu > g { 0 } else { g - wu };
        let t = syn ^ d.r[u];
        st.probes += 1;
        let mut done = false;
        if need != 0 && (d.low >= np || d.w[d.low] <= need) {
            // every admissible v has index < LOWN: look it up in the small table
            done = true;
            let k = ((t >> 1) as usize) & LKEY;
            let (a, b) = (d.loff[k] as usize, d.loff[k + 1] as usize);
            for e in a..b {
                let v = d.lidx[e] as usize;
                if v > u && d.w[v] > need {
                    let tt = t ^ d.lr[e];
                    if (tt >> 1) & KEYMASK == 0 { st.keyhits += 1; if (tt & mask) == 0 { st.f128 += 1; survivor(d, st, u, v); } }
                }
            }
        }
        if !done {
            let k = ((t >> 1) & KEYMASK) as usize;
            let (a, b) = (d.off[k] as usize, d.off[k + 1] as usize);
            for e in a..b {
                let v = d.tidx[e] as usize;
                if v > u && (need == 0 || d.w[v] > need) {
                    st.keyhits += 1;
                    if ((t ^ d.tr[e]) & mask) == 0 { st.f128 += 1; survivor(d, st, u, v); }
                }
            }
        }
        u += 1;
    }
}

fn leaf(d: &D, st: &mut St, i: usize, s: u128, syn: u128, mask: u128, h: usize) {
    st.leaves += 1;
    if i > st.maxidx { st.maxidx = i; }
    let np = d.np;
    if d.mode == 0 {
        let hp = if h == NONE { i } else { h };
        if s > d.two {
            st.n59 += 1;
            st.h59[hp] += 1;
            if hp < st.minh59 { st.minh59 = hp; }
            return;
        }
        if s + SLACK > d.two { st.amb += 1; return; }
        let g = d.two - s;
        if g < st.ming { st.ming = g; }
        let n1 = pp(&d.w[i..], g);
        if i + n1 == np { st.unb += 1; }
        st.n60[hp] += n1 as u64;
        let thr = if g > d.eps7 { g - d.eps7 } else { 0 };
        let n2 = pp(&d.w[i..], thr);
        st.near[hp] += (n2 - n1) as u64;
        return;
    }
    if d.mode != 3 {
        if (st.leaves - 1) % d.nsh != d.sh || st.leaves - 1 < d.start { return; }
    }
    st.done += 1;
    assert!((mask >> 1) & KEYMASK == KEYMASK, "a support without a prime <= 73 passed the mass test");
    let sup = s + SLACK > d.two;
    let g = if sup { 0 } else { d.two - s - SLACK };
    if sup { st.nsup += 1; }
    if d.mode == 3 {
        // number of u with some admissible v
        let nu = if sup { np - i } else {
            let mut lo = i; let mut hi = np; // first index where predicate fails
            while lo < hi { let m = (lo + hi) / 2; let wn = if m + 1 < np { d.w[m + 1] } else { 0 }; if d.w[m] + wn > g { lo = m + 1 } else { hi = m } }
            lo - i
        };
        st.probes += nu as u64;
        return;
    }
    if d.mode == 1 { search_leaf(d, st, i, sup, g, syn, mask); }
    let mut u = if d.mode == 1 { np } else { i };
    while u < np {
        let wu = d.w[u];
        if !sup {
            let wn = if u + 1 < np { d.w[u + 1] } else { 0 };
            if wu + wn <= g { break; }
        }
        let need = if sup || wu > g { 0 } else { g - wu };
        let t = syn ^ d.r[u];
        st.probes += 1;
        if d.mode == 1 {
            let k = ((t >> 1) & KEYMASK) as usize;
            let (a, b) = (d.off[k] as usize, d.off[k + 1] as usize);
            for e in a..b {
                let v = d.tidx[e] as usize;
                if v > u && d.w[v] > need {
                    st.keyhits += 1;
                    if ((t ^ d.tr[e]) & mask) == 0 { st.f128 += 1; survivor(d, st, u, v); }
                }
            }
        } else {
            let mut v = u + 1;
            while v < np && d.w[v] > need {
                st.nsupports += 1;
                let tt = t ^ d.r[v];
                let mb: u128 = ((1u128 << 41) - 1) ^ ((1u128 << 21) - 1); // coordinates 21..=40 : primes 79..179
                if (tt & mask & mb) == 0 { st.amb += 1; }
                if st.nsupports <= 3000 && d.p[v] < 719 {
                    let mut list: Vec<u64> = st.stack.iter().map(|&i| d.p[i as usize] as u64).collect();
                    list.push(d.p[u] as u64); list.push(d.p[v] as u64);
                    let (_, bad) = full_check(&list);
                    let mf = mask | (1u128 << u) | (1u128 << v);
                    if bad != (tt & mf).count_ones() as usize { st.unb += 1; }
                }
                if (tt >> 1) & KEYMASK == 0 {
                    st.keyhits += 1;
                    if (tt & mask) == 0 { st.f128 += 1; survivor(d, st, u, v); }
                }
                v += 1;
            }
        }
        u += 1;
    }
    if st.done & 0x3FF == 0 || sup {
        let el = st.t0.elapsed().as_secs_f64();
        if el - st.last > 30.0 {
            st.last = el;
            println!("PROGRESS leafindex={} done={} sup={} probes={} keyhits={} f128={} full={} t={:.0}s",
                     st.leaves, st.done, st.nsup, st.probes, st.keyhits, st.f128, st.full, el);
        }
    }
}

fn rec(d: &D, st: &mut St, i: usize, cnt: usize, s: u128, syn: u128, mask: u128, h: usize) {
    if cnt == TARGET { leaf(d, st, i, s, syn, mask, h); return; }
    let rem = TARGET - cnt;
    let thr = if d.mode == 0 { d.two - d.eps7 } else { d.two };
    let mut j = i;
    loop {
        if d.mode == 0 { assert!(j + rem + 1 < PRE && j + rem + 1 < d.np, "prime table too short"); }
        else { if j + rem + 2 > d.np { break; } assert!(j + rem + 2 < PRE, "prefix table too short"); }
        let mut best = s + d.pre[j + rem] - d.pre[j] + SLACK + d.w[j + rem];
        if d.mode != 0 { best += d.w[j + rem + 1]; }
        if best <= thr { break; }
        let h2 = if h == NONE && j > i { i } else { h };
        let (syn2, mask2) = if d.mode != 0 && d.mode != 3 {
            (syn ^ d.r[j], if j >= 1 && j < 128 { mask | (1u128 << j) } else { mask })
        } else if d.mode == 3 { (0, if j >= 1 && j < 128 { mask | (1u128 << j) } else { mask }) } else { (0, 0) };
        st.stack.push(j as u32);
        rec(d, st, j + 1, cnt + 1, s + d.w[j], syn2, mask2, h2);
        st.stack.pop();
        j += 1;
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let mode: u8 = match a[1].as_str() { "census" => 0, "search" => 1, "naive" => 2, "count" => 3, _ => panic!("mode") };
    let x: usize = a[2].parse().unwrap();
    let sh: u64 = if a.len() > 3 { a[3].parse().unwrap() } else { 0 };
    let nsh: u64 = if a.len() > 4 { a[4].parse().unwrap() } else { 1 };
    let start: u64 = if a.len() > 5 { a[5].parse().unwrap() } else { 0 };
    let t0 = Instant::now();
    // sieve
    let mut comp = vec![false; x + 1];
    let mut p: Vec<u32> = Vec::new();
    for n in 2..=x {
        if !comp[n] {
            p.push(n as u32);
            let mut m = n * n;
            while m <= x { comp[m] = true; m += n; }
        }
    }
    drop(comp);
    let np = p.len();
    let scale: u128 = 1u128 << SB;
    let w: Vec<u128> = p.iter().map(|&q| scale / q as u128).collect();
    let mut pre = vec![0u128; PRE.min(np) + 1];
    for k in 0..PRE.min(np) { pre[k + 1] = pre[k] + w[k]; }
    println!("primes <= {} : {}   p[58]={} p[59]={} p[60]={}", x, np, p[58], p[59], p[60]);
    for k in [58usize, 59, 60, 61, 62] {
        // S_k as a decimal, 12 digits, floor
        let v = pre[k];
        let ip = v >> SB; let fp = ((v & (scale - 1)) * 100_000_000u128) >> SB;
        println!("S_{} = {}.{:08} (floor, sum of the first {} prime reciprocals)", k, ip, fp, k);
    }
    // Legendre rows over the first 128 primes
    let mut r: Vec<u128> = Vec::new();
    let mut off: Vec<u32> = Vec::new();
    let mut tr: Vec<u128> = Vec::new();
    let mut tidx: Vec<u32> = Vec::new();
    if mode == 1 || mode == 2 {
        r = vec![0u128; np];
        for c in 1..128usize.min(np) {
            let q = p[c] as usize;
            let mut qr = vec![false; q];
            for z in 1..q { qr[(z * z) % q] = true; }
            for (i, &u) in p.iter().enumerate() {
                let m = (u as usize) % q;
                if m != 0 && !qr[m] { r[i] |= 1u128 << c; }
            }
        }
        if mode == 1 {
            let nk = (KEYMASK as usize) + 1;
            let mut cntk = vec![0u32; nk + 1];
            for i in 0..np { cntk[(((r[i] >> 1) & KEYMASK) as usize) + 1] += 1; }
            for k in 0..nk { cntk[k + 1] += cntk[k]; }
            off = cntk.clone();
            tr = vec![0u128; np];
            tidx = vec![0u32; np];
            let mut pos = cntk;
            for i in 0..np {
                let k = ((r[i] >> 1) & KEYMASK) as usize;
                let e = pos[k] as usize; pos[k] += 1;
                tr[e] = r[i]; tidx[e] = i as u32;
            }
        }
        println!("tables built t={:.1}s", t0.elapsed().as_secs_f64());
    }
    let low = LOWN.min(np);
    let mut loff: Vec<u32> = vec![0; LKEY + 2]; let mut lr: Vec<u128> = Vec::new(); let mut lidx: Vec<u32> = Vec::new();
    if mode == 1 {
        for i in 0..low { loff[(((r[i] >> 1) as usize) & LKEY) + 1] += 1; }
        for k in 0..=LKEY { loff[k + 1] += loff[k]; }
        lr = vec![0u128; low]; lidx = vec![0u32; low];
        let mut pos = loff.clone();
        for i in 0..low { let k = ((r[i] >> 1) as usize) & LKEY; let e = pos[k] as usize; pos[k] += 1; lr[e] = r[i]; lidx[e] = i as u32; }
    }
    let d = D { np, p, w, pre, two: 2 * scale, eps7: scale / 10_000_000, r, off, tr, tidx, low, loff, lr, lidx, mode, sh, nsh, start };
    let mut st = St { leaves: 0, done: 0, nsup: 0, probes: 0, keyhits: 0, f128: 0, full: 0, nsupports: 0, maxidx: 0,
        stack: Vec::new(), t0, last: 0.0, n59: 0, amb: 0, n60: vec![0; PRE], near: vec![0; PRE], h59: vec![0; PRE],
        unb: 0, ming: u128::MAX, minh59: NONE };
    rec(&d, &mut st, 0, 0, 0, 0, 0, NONE);
    let el = st.t0.elapsed().as_secs_f64();
    if mode == 0 {
        println!("CENSUS X={} : 59-sets W with S(W)+1/next > 2-1e-7 : {}", x, st.leaves);
        println!("  supercritical 59-sets (S(W) > 2, certified): N59 = {}  ambiguous = {}", st.n59, st.amb);
        if st.minh59 != NONE { println!("  least omitted prime over supercritical 59-sets: min = {}", d.p[st.minh59]); }
        println!("  subcritical W whose admissible u reach the table end (u-range > X): {}", st.unb);
        let g = st.ming; let inv = if g > 0 { scale / g } else { 0 };
        println!("  least positive gap 2-S(W): about 1/{}", inv);
        println!("  h = least prime not in W ; n59[h] ; single-tail 60-cores with S>2 (u<=X) ; cores with 2-1e-7<S<=2");
        let (mut t59, mut t60, mut tn) = (0u64, 0u64, 0u64);
        for k in 0..PRE { if st.h59[k] + st.n60[k] + st.near[k] > 0 {
            println!("  h={:5} {:10} {:14} {:10}", d.p[k], st.h59[k], st.n60[k], st.near[k]);
            t59 += st.h59[k]; t60 += st.n60[k]; tn += st.near[k]; } }
        println!("  totals: {} {} {}", t59, t60, tn);
        println!("  largest index reached by W: next-index {} (prime {})", st.maxidx, d.p[st.maxidx]);
    } else {
        println!("  naive-only: passB(coords 79..179)={} selftest_mismatch={}", st.amb, st.unb);
        println!("DONE mode={} X={} shard={}/{} start={} leaves(W)={} processed={} supercriticalW={} probes(W,u)={} keyhits={} f128={} full={} supports={} maxWnext={} t={:.0}s",
                 a[1], x, sh, nsh, start, st.leaves, st.done, st.nsup, st.probes, st.keyhits, st.f128, st.full, st.nsupports, d.p[st.maxidx.min(np-1)], el);
    }
}
