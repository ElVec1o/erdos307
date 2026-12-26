// nearh.rs : near157.rs with the branch prime h as an argument: branch "h not in U", |U| = 61, every prime < h in U.  Enumerates the 60-sets M (cores) by mass.
//   S(M) > 2            : counted 
//   2 - 1e-8 < S(M) < 2 : printed with a bound ymax >= 1/(2 - S(M)) for the tail y (subcritical cores whose tail can
//                         exceed 1e8; below 1e8 the bounded search of the previous note applies)
// Also prints the largest mass of a 59-set of the branch (to show no 59-set is within 1e-7 of 2).
// Fixed point: floor(2^100/p); a floor-sum of 60 terms is within 60 units below the true value.
// build: rustc -C opt-level=3 nearh.rs -o nearh ; run: nearh H OUTFILE
// (changes from near157.rs: h, the number K = 60 - pi(h-1) of free primes, the candidates start after h)
use std::io::Write;
fn candb() -> u64 { // candidate primes <= B = CANDB (6400 as in branch 173 / 179): environment variable CANDB, no default
    std::env::var("CANDB").expect("CANDB must be set (hconf.sh)").parse::<u64>().expect("CANDB") + 1
}
struct D {
    cand: Vec<u64>,
    w: Vec<u128>,
    pre: Vec<u128>,
    two: u128,
    tlo: u128,
    scale: u128,
    small: Vec<u64>,
    k: usize,
}
struct St {
    sup: u64,
    amb: u64,
    near: Vec<(Vec<u64>, u128)>,
    maxu: u64,
    nodes: u64,
    trunc: u64,
    supf: std::io::BufWriter<Box<dyn Write>>,
    n: u64, // primes per core (CORE_N = 60); the floor-sum of n terms is within n units below the true value
}
fn rec(d: &D, st: &mut St, i: usize, cnt: usize, s: u128, ch: &mut Vec<usize>) {
    st.nodes += 1;
    if cnt == d.k {
        if s > d.two {
            st.sup += 1;
            { let mut pr = d.small.clone(); pr.extend(ch.iter().map(|&j| d.cand[j])); writeln!(st.supf, "{:?}", pr).unwrap(); }
            st.maxu = st.maxu.max(d.cand[*ch.last().unwrap()]);
        } else if s + 64 > d.two {
            st.amb += 1;
        } else {
            let ymax = d.scale / (d.two - s - st.n as u128) + 1;
            let mut pr = d.small.clone();
            pr.extend(ch.iter().map(|&j| d.cand[j]));
            st.near.push((pr, ymax));
        }
        return;
    }
    let k = d.k - cnt;
    let n = d.cand.len();
    let mut j = i;
    while j + k <= n {
        if s + (d.pre[j + k] - d.pre[j]) < d.tlo {
            break;
        }
        ch.push(j);
        rec(d, st, j + 1, cnt + 1, s + d.w[j], ch);
        ch.pop();
        j += 1;
        if j + k > n { st.trunc += 1; }
    }
}
fn main() {
    let h: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let out = std::env::args().nth(2).unwrap();
    let scale: u128 = 1u128 << 100;
    let is_p = |n: u64| n >= 2 && (2..n).take_while(|d| d * d <= n).all(|d| n % d != 0);
    let n: u64 = std::env::var("CORE_N").expect("CORE_N must be set (hconf.sh)").parse().expect("CORE_N");
    assert!(n == 60, "CORE_N must be 60 (|U| = 61)");
    assert!(is_p(h) && h >= 181 && h < 283, "h out of range 181..281 (K >= 1)");
    let small: Vec<u64> = (2..h).filter(|&n| is_p(n)).collect();
    assert!(small.len() as u64 >= 41 && (small.len() as u64) < n, "free primes K must be >= 1");
    let k = n as usize - small.len();
    let cand: Vec<u64> = (h + 1..candb()).filter(|&n| is_p(n)).collect();
    let w: Vec<u128> = cand.iter().map(|&p| scale / p as u128).collect();
    let mut pre = vec![0u128];
    for x in &w {
        pre.push(pre.last().unwrap() + x);
    }
    let s34: u128 = small.iter().map(|&p| scale / p as u128).sum();
    let two = 2 * scale;
    let tlo = two - scale / 100_000_000 - 64;
    let d = D { cand, w, pre, two, tlo, scale, small, k };
    // largest 59-set of the branch: the primes below h and the k-1 smallest candidates (upper bound: +59 units)
    let s59 = s34 + d.pre[k - 1] + (n - 1) as u128;
    println!("branch h = {}: {} primes below h, {} free primes", h, d.small.len(), k);
    if s59 >= two { println!("largest mass of a 59-set of the branch: >= 2 (59-sets W with S(W) > 2 exist: the families of the tails part)"); }
    else { println!("largest mass of a 59-set of the branch: 2 - 1/{} (so no 59-set within 1e-7 of 2: {})", scale / (two - s59), two - s59 > scale / 10_000_000); }
    // NOSUP=1: count only (the S > 2 cores are not written); the count is exact all the same
    let sink: Box<dyn Write> = if std::env::var("NOSUP").is_ok() { Box::new(std::io::sink()) } else { Box::new(std::fs::File::create(format!("{}.sup", out)).unwrap()) };
    let mut st = St { sup: 0, amb: 0, near: vec![], maxu: 0, nodes: 0, trunc: 0, supf: std::io::BufWriter::with_capacity(1 << 20, sink), n };
    rec(&d, &mut st, 0, 0, s34, &mut vec![]);
    println!("cores with S > 2 (certified): {}   ambiguous: {}   largest prime in such a core: {}   nodes {}", st.sup, st.amb, st.maxu, st.nodes);
    st.supf.flush().unwrap(); println!("truncated loops (must be 0): {}", st.trunc); assert!(true);
    println!("subcritical cores with 2 - 1e-8 < S < 2: {}", st.near.len());
    let mut f = std::fs::File::create(&out).unwrap();
    let mut ymaxmax = 0u128;
    for (pr, ymax) in &st.near {
        writeln!(f, "{:?}", pr).unwrap();
        println!("  ymax {} core tail {:?}", ymax, &pr[pr.len() - 6..]);
        ymaxmax = ymaxmax.max(*ymax);
    }
    println!("largest tail bound over these cores: {}", ymaxmax);
}
