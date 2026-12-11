// wit.rs : level 61, single-tail cores. For every 60-set M (the "core": U = M + {y}, y = max U) with
// reciprocal sum S(M) > 2 whose least omitted prime h lies in [hlo, hhi], test two obstructions that
// exclude EVERY tail y at once (the idea of the witness test is Royce's, Lemma "tail" of his manuscript):
//   (a+b)^2 = M + (F(M)+2M) y ,  (a-b)^2 = M + (F(M)-2M) y        (F = arithmetic derivative)
//   => M is a square modulo every divisor of c+ = F(M)+2M and of c- = F(M)-2M.
//   (J) whole-coefficient Jacobi symbol (M / c+-) = -1                      (no factoring)
//   (W) a prime w <= B, w not in M, with w | c+- and (M | w) = -1.
// Here w | c+-  <=>  sum_{p|M} p^{-1} = -+2 (mod w), so no big-number arithmetic is needed for (W).
// (J) is computed by quadratic reciprocity from small residues; the output file "sample" lets PARI/GP
// recompute both symbols with kronecker() on the actual 115-digit integers.
// Mass arithmetic as in l61.rs: floor(2^100/p), a core is taken only if its floor-sum exceeds 2 (certified
// S > 2); cores within 64 units below are counted as "ambiguous" (expected and observed: 0).
// usage: wit hlo hhi B X dump_hmax outprefix
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

const SB: u32 = 100;
const SLACK: u128 = 64;
const NONE: usize = usize::MAX;
const PRE: usize = 6000;
const TARGET: usize = 59;
const NPM: usize = 600;

struct D {
    np: usize, p: Vec<u32>, w: Vec<u128>, pre: Vec<u128>, two: u128,
    hlo: u32, hhi: u32, dump_hmax: u32,
    wl: Vec<u32>, inv: Vec<Vec<u16>>, nr: Vec<Vec<bool>>, pm: Vec<Vec<u16>>,
}
struct St {
    stack: Vec<u32>, t0: Instant, last: f64,
    wleaves: u64, supw: Vec<u64>, amb: u64,
    tot: Vec<u64>, kj: Vec<u64>, kw: Vec<u64>, kboth: Vec<u64>, surv: Vec<u64>, nsample: Vec<u64>,
    sum: Vec<u32>, par: Vec<bool>, inw: Vec<bool>,
    dump: BufWriter<File>, sample: BufWriter<File>,
}

fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut r: u64 = 1; b %= m;
    while e > 0 { if e & 1 == 1 { r = ((r as u128 * b as u128) % m as u128) as u64; } b = ((b as u128 * b as u128) % m as u128) as u64; e >>= 1; }
    r
}

// Jacobi symbol (M / c) for c = F(M) +- 2M (the two values coincide), M = product of the list (contains 2).
fn whole_jacobi(list: &[u64]) -> i32 {
    let mut m2: u64 = 1; let mut sl: u64 = 0; let mut n3 = 0u32; let mut neg = 0u32;
    for &l in list {
        if l == 2 { continue; }
        m2 = (m2 * (l % 8)) % 8; sl = (sl + l) % 4; if l % 4 == 3 { n3 += 1; }
        let mut prod: u64 = 1;
        for &x in list { if x != l { prod = ((prod as u128 * (x % l) as u128) % l as u128) as u64; } }
        if powmod(prod, (l - 1) / 2, l) != 1 { neg += 1; }   // (c / l) = (M/l | l)
    }
    let c8 = (m2 * (1 + 2 * sl) + 4) % 8;                     // c mod 8 (odd)
    let mut j: i32 = if c8 == 1 || c8 == 7 { 1 } else { -1 }; // (2 / c)
    if neg % 2 == 1 { j = -j; }
    if c8 % 4 == 3 && n3 % 2 == 1 { j = -j; }                 // reciprocity signs
    j
}

fn leaf(d: &D, st: &mut St, i: usize, s: u128, h: usize) {
    let hp = if h == NONE { i } else { h };
    let hprime = d.p[hp];
    if hprime < d.hlo || hprime > d.hhi { return; }
    let hi = hp;
    if s + SLACK > d.two { if s > d.two { st.supw[hi] += 1; } else { st.amb += 1; } return; }
    let g = d.two - s;
    let n1 = d.w[i..].partition_point(|&x| x > g);
    assert!(i + n1 < d.np, "u-range reaches the end of the prime table");
    let n2 = d.w[i..].partition_point(|&x| x > g - SLACK);
    st.amb += (n2 - n1) as u64;
    if n1 == 0 { return; }
    st.wleaves += 1;
    let nw = d.wl.len();
    for wi in 0..nw {
        let wv = d.wl[wi];
        let mut sum: u32 = 0; let mut par = false; let mut inw = false;
        for &idx in st.stack.iter() {
            let m = d.pm[idx as usize][wi] as usize;
            if m == 0 { inw = true; break; }
            sum += d.inv[wi][m] as u32; par ^= d.nr[wi][m];
        }
        st.sum[wi] = sum % wv; st.par[wi] = par; st.inw[wi] = inw;
    }
    let mut list: Vec<u64> = st.stack.iter().map(|&k| d.p[k as usize] as u64).collect();
    list.push(0);
    for u in i..i + n1 {
        let pu = d.p[u];
        st.tot[hi] += 1;
        let mut killed_w = 0u32;
        for wi in 0..nw {
            if st.inw[wi] { continue; }
            let wv = d.wl[wi];
            let m = (pu % wv) as usize;
            if m == 0 { continue; }
            let t = (st.sum[wi] + d.inv[wi][m] as u32) % wv;
            if (t == 2 || t == wv - 2) && (st.par[wi] ^ d.nr[wi][m]) { killed_w = wv; break; }
        }
        list[TARGET] = pu as u64;
        let j = whole_jacobi(&list);
        let killed_j = j == -1;
        if killed_j { st.kj[hi] += 1; }
        if killed_w != 0 { st.kw[hi] += 1; }
        if killed_j && killed_w != 0 { st.kboth[hi] += 1; }
        if !killed_j && killed_w == 0 {
            st.surv[hi] += 1;
            if hprime <= d.dump_hmax { writeln!(st.dump, "{:?}", list).unwrap(); }
        }
        if st.nsample[hi] < 400 {
            st.nsample[hi] += 1;
            writeln!(st.sample, "[{:?},{},{}]", list, j, killed_w).unwrap();
        }
    }
    let el = st.t0.elapsed().as_secs_f64();
    if el - st.last > 30.0 { st.last = el; println!("PROGRESS Wleaves={} t={:.0}s", st.wleaves, el); }
}

fn rec(d: &D, st: &mut St, i: usize, cnt: usize, s: u128, h: usize) {
    if cnt == TARGET { leaf(d, st, i, s, h); return; }
    let rem = TARGET - cnt;
    let mut j = i;
    loop {
        assert!(j + rem + 1 < PRE && j + rem + 1 < d.np);
        let best = s + d.pre[j + rem] - d.pre[j] + SLACK + d.w[j + rem];
        if best <= d.two { break; }
        let h2 = if h == NONE && j > i { i } else { h };
        if h2 != NONE && d.p[h2] < d.hlo { j += 1; continue; }   // least omitted prime already below the range
        assert!(j < NPM, "W prime index beyond residue table");
        st.stack.push(j as u32);
        rec(d, st, j + 1, cnt + 1, s + d.w[j], h2);
        st.stack.pop();
        j += 1;
    }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    let hlo: u32 = a[1].parse().unwrap(); let hhi: u32 = a[2].parse().unwrap();
    let b: usize = a[3].parse().unwrap(); let x: usize = a[4].parse().unwrap();
    let dump_hmax: u32 = a[5].parse().unwrap(); let prefix = &a[6];
    let t0 = Instant::now();
    let mut comp = vec![false; x + 1]; let mut p: Vec<u32> = Vec::new();
    for n in 2..=x { if !comp[n] { p.push(n as u32); let mut m = n * n; while m <= x { comp[m] = true; m += n; } } }
    drop(comp);
    let np = p.len(); let scale: u128 = 1u128 << SB;
    let w: Vec<u128> = p.iter().map(|&q| scale / q as u128).collect();
    let mut pre = vec![0u128; PRE.min(np) + 1];
    for k in 0..PRE.min(np) { pre[k + 1] = pre[k] + w[k]; }
    let wl: Vec<u32> = p.iter().cloned().filter(|&q| q > 2 && (q as usize) <= b).collect();
    let mut inv: Vec<Vec<u16>> = Vec::new(); let mut nr: Vec<Vec<bool>> = Vec::new();
    for &q in wl.iter() {
        let q = q as usize;
        let mut iv = vec![0u16; q]; let mut res = vec![false; q];
        for z in 1..q { iv[z] = powmod(z as u64, (q - 2) as u64, q as u64) as u16; res[(z * z) % q] = true; }
        let mut nn = vec![false; q]; for z in 1..q { nn[z] = !res[z]; }
        inv.push(iv); nr.push(nn);
    }
    let pm: Vec<Vec<u16>> = (0..NPM).map(|k| wl.iter().map(|&q| (p[k] % q) as u16).collect()).collect();
    println!("tables: {} primes <= {}, {} witness primes <= {}, t={:.1}s", np, x, wl.len(), b, t0.elapsed().as_secs_f64());
    let nw = wl.len();
    let d = D { np, p, w, pre, two: 2 * scale, hlo, hhi, dump_hmax, wl, inv, nr, pm };
    let mut st = St { stack: Vec::new(), t0, last: 0.0, wleaves: 0, supw: vec![0; PRE], amb: 0,
        tot: vec![0; PRE], kj: vec![0; PRE], kw: vec![0; PRE], kboth: vec![0; PRE], surv: vec![0; PRE], nsample: vec![0; PRE],
        sum: vec![0; nw], par: vec![false; nw], inw: vec![false; nw],
        dump: BufWriter::new(File::create(format!("{}_survivors.txt", prefix)).unwrap()),
        sample: BufWriter::new(File::create(format!("{}_sample.txt", prefix)).unwrap()) };
    rec(&d, &mut st, 0, 0, 0, NONE);
    st.dump.flush().unwrap(); st.sample.flush().unwrap();
    println!("WIT h in [{},{}] B={} : W-leaves={} ambiguous={} t={:.0}s", hlo, hhi, b, st.wleaves, st.amb, st.t0.elapsed().as_secs_f64());
    println!("  h ; supercritical cores ; killed by Jacobi (J) ; killed by small witness (W) ; by both ; survivors ; two-tail W");
    let mut tt = [0u64; 5];
    for k in 0..PRE { if st.tot[k] + st.supw[k] > 0 {
        println!("  h={:4} {:9} {:9} {:9} {:9} {:9} {:6}", d.p[k], st.tot[k], st.kj[k], st.kw[k], st.kboth[k], st.surv[k], st.supw[k]);
        tt[0] += st.tot[k]; tt[1] += st.kj[k]; tt[2] += st.kw[k]; tt[3] += st.kboth[k]; tt[4] += st.surv[k]; } }
    println!("  total  {:9} {:9} {:9} {:9} {:9}", tt[0], tt[1], tt[2], tt[3], tt[4]);
}
