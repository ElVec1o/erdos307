// famcount.rs (branch181; h from BRANCH_H) : independent recount of the 59-sets of branch h (no wmax lemma, no GP).  W = {p < h} u F, |F| = 59 - pi(h-1), F primes in (h, 4000].
// Fixed point 2^120, floor reciprocals: computed sum s_c satisfies s_c <= S < s_c + 60 ulp.  DFS over F in increasing order, pruned when
// the current sum plus the reciprocals of the next k candidates (the largest possible completion) cannot exceed thr.  Prints every set
// with S > 2 - 1/6400 as "S>2" or "S<2" (or AMBIG if within 60 ulp of 2 or of thr), then n1 and the free primes.
fn isp(n: u64) -> bool { if n < 2 { return false; } let mut d = 2; while d * d <= n { if n % d == 0 { return false; } d += 1; } true }
const SC: u32 = 120;
fn rc(p: u64) -> u128 { (1u128 << SC) / p as u128 }
fn main() {
    let h: u64 = std::env::var("BRANCH_H").expect("BRANCH_H not set (source hconf.sh)").parse().expect("BRANCH_H");
    assert!(isp(h) && h >= 181 && h < 283);
    let small: Vec<u64> = (2..h).filter(|&n| isp(n)).collect();
    let kf = 59 - small.len(); // |F| = 59 - (number of primes below h)
    let cand: Vec<u64> = (h + 1..=4000).filter(|&n| isp(n)).collect();
    let s0: u128 = small.iter().map(|&p| rc(p)).sum();
    let two: u128 = 2u128 << SC; let thr: u128 = two - (1u128 << SC) / 6400 - 1; // floor(2^120/6400) rounds thr up at most 1 ulp: test with margin
    let w: Vec<u128> = cand.iter().map(|&p| rc(p)).collect();
    let mut pre = vec![0u128; w.len() + 1]; for i in 0..w.len() { pre[i + 1] = pre[i] + w[i]; }
    let n1s = small.iter().filter(|&&p| p % 4 == 1).count();
    let mut out: Vec<(u128, Vec<u64>)> = Vec::new(); let mut nodes = 0u64;
    fn rec(i: usize, ch: &mut Vec<u64>, s: u128, cand: &[u64], w: &[u128], pre: &[u128], thr: u128, out: &mut Vec<(u128, Vec<u64>)>, nodes: &mut u64, kf: usize) {
        *nodes += 1; let k = kf - ch.len();
        if k == 0 { if s + 60 > thr { out.push((s, ch.clone())); } return; }
        let mut j = i;
        while j + k <= cand.len() { if s + pre[j + k] - pre[j] + 60 <= thr { break; } ch.push(cand[j]); rec(j + 1, ch, s + w[j], cand, w, pre, thr, out, nodes, kf); ch.pop(); j += 1; }
        if j + k > cand.len() && k > 0 { eprintln!("TRUNCATED at depth {}", ch.len()); }
    }
    let mut ch = Vec::new(); rec(0, &mut ch, s0, &cand, &w, &pre, thr, &mut out, &mut nodes, kf);
    let (mut gt, mut lt, mut amb) = (0, 0, 0);
    for (s, f) in &out {
        let n1 = n1s + f.iter().filter(|&&p| p % 4 == 1).count();
        let tag = if *s >= two { gt += 1; "S>2" } else if *s + 60 <= two && *s > thr { lt += 1; "S<2" } else { amb += 1; "AMBIG" };
        println!("{} n1 {} mod4 {} F {:?}", tag, n1, n1 % 4, f);
    }
    eprintln!("nodes {} sets {} S>2 {} S<2 {} ambiguous {}", nodes, out.len(), gt, lt, amb);
}
