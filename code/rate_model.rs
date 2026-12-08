// Sampled density of sigma(a)*sigma(b) at 1 in the independence model (rem:ratemodel). Heuristic.
// Build: rustc -O rate_model.rs   Run: ./rate_model
fn main() {
    let lim = 20000usize;
    let mut comp = vec![false; lim + 1];
    let mut ps = Vec::new();
    for i in 2..=lim { if !comp[i] { ps.push(i as f64); let mut j = i * i; while j <= lim { comp[j] = true; j += i; } } }
    let mut seed = 0x9E3779B97F4A7C15u64;
    let mut rnd = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; (seed >> 11) as f64 / (1u64 << 53) as f64 };
    for &t in &[1100.0f64, 1320.0, 1550.0] {
        // base weights; local factor p/(p-1) put on the b-branch
        let mut lm = 0.0; let mut q = Vec::new();
        for &p in &ps {
            let a0 = (p - 1.0) / (p * p); let b0 = (1.0 - 1.0 / p) * (1.0 - 1.0 / p) / p * (p / (p - 1.0)); let w0 = (1.0 - 1.0 / p) * (1.0 - 1.0 / p);
            let x = t / p; let d = (-x).exp(); let z = a0 + b0 + w0 * d; lm += x + z.ln(); q.push((a0 / z, (a0 + b0) / z, 1.0 / p));
        }
        for &h in &[0.003f64, 0.001, 0.0003] {
            let n = 2_000_000; let mut sum = 0.0; let mut sq = 0.0; let mut hits = 0u64; let mut msum = 0.0;
            for _ in 0..n {
                let (mut s, mut u) = (0.0f64, 0.0f64);
                for &(x, y, ip) in &q { let r = rnd(); if r < x { s += ip } else if r < y { u += ip } }
                msum += s + u;
                if (s * u - 1.0).abs() < h { let w = (-t * (s + u - 2.0 - (s * u - 1.0))).exp(); sum += w; sq += w * w; hits += 1; }
            }
            let mean = sum / n as f64; let se = ((sq / n as f64 - mean * mean) / n as f64).sqrt();
            let log10c = (mean.ln() + lm - 2.0 * t - (2.0 * h).ln()) / std::f64::consts::LN_10;
            println!("t={t} h={h} hits={hits} meanS={:.4} log10C={:.2} rel.se={:.3}", msum / n as f64, log10c, se / mean);
        }
    }
}
