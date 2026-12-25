// common.rs : shared helpers for wheel.rs and mitm.rs (included with include!).
// Core = 60 primes M (U minus its largest prime y), branch "167 not in U": lines of the survivor file
// that contain 163 and do not contain 167.
use std::fs;

pub fn pow_mod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r: u128 = 1;
    let mm = m as u128;
    let mut b = (a % m) as u128;
    a = 0;
    let _ = a;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % mm;
        }
        b = b * b % mm;
        e >>= 1;
    }
    r as u64
}
/// Legendre symbol (a|p), p odd prime; 0 if p | a.
pub fn leg(a: u64, p: u64) -> i32 {
    let a = a % p;
    if a == 0 {
        return 0;
    }
    if pow_mod(a, (p - 1) / 2, p) == 1 {
        1
    } else {
        -1
    }
}
pub fn inv_mod_prime(a: u64, p: u64) -> u64 {
    pow_mod(a, p - 2, p)
}

pub struct Core {
    pub id: usize,      // line index among the selected cores
    pub pr: Vec<u64>,   // 60 primes ascending, pr[0] = 2
    pub c: Vec<i32>,    // c[i] = (prod_{q != pr[i]} q | pr[i]) for odd pr[i]; c[0] = 0
    pub y8: u64,        // the class of y mod 8 forced by y*A + M = odd square
}

pub fn mk_core(id: usize, pr: Vec<u64>) -> Core {
    assert!(pr[0] == 2);
    for i in 1..pr.len() {
        assert!(pr[i] > pr[i - 1] && pr[i] < (1u64 << 40));
    }
    let mut c = vec![0i32; pr.len()];
    for i in 1..pr.len() {
        let p = pr[i];
        let mut prod = 1u64;
        for j in 0..pr.len() {
            if j != i {
                prod = prod * (pr[j] % p) % p;
            }
        }
        c[i] = leg(prod, p);
        assert!(c[i] != 0);
    }
    // M mod 8 and F(M) = sum M/q mod 8
    let mut m8 = 1u64;
    for &q in &pr {
        m8 = m8 * (q % 8) % 8;
    }
    let mut f8 = 0u64;
    for i in 0..pr.len() {
        let mut t = 1u64;
        for j in 0..pr.len() {
            if j != i {
                t = t * (pr[j] % 8) % 8;
            }
        }
        f8 = (f8 + t) % 8;
    }
    let a8 = (f8 + 2 * m8) % 8;
    assert!(a8 % 2 == 1);
    let mut y8 = 0;
    let mut cnt = 0;
    for y in [1u64, 3, 5, 7] {
        if (y * a8 + m8) % 8 == 1 {
            y8 = y;
            cnt += 1;
        }
    }
    assert!(cnt == 1);
    Core { id, pr, c, y8 }
}

/// Reads the cores of the branch h = 167 (60 primes, contain 163, do not contain 167).
pub fn load_cores(path: &str) -> Vec<Core> {
    let txt = fs::read_to_string(path).expect("read cores");
    let mut out = Vec::new();
    for line in txt.lines() {
        let t = line.trim().trim_start_matches('[').trim_end_matches(']');
        if t.is_empty() {
            continue;
        }
        let pr: Vec<u64> = t.split(',').map(|s| s.trim().parse::<u64>().unwrap()).collect();
        if pr.len() == 60 && pr.contains(&163) && !pr.contains(&167) {
            let id = out.len();
            out.push(mk_core(id, pr));
        }
    }
    out
}
