#![cfg(any(target_arch = "x86", target_arch = "x86_64"))]
use std::arch::x86_64::_rdtsc;  // on x86 use std::arch::x86::_rdtsc
use frodokem::frodokem::{frodokem_keygen, frodokem_encaps, frodokem_decaps,
                         Frodo640, Frodo976, Frodo1344, Params};

#[inline(always)]
fn fence() {
    // Serialize to reduce out-of-order effects around rdtsc
    #[cfg(target_arch = "x86_64")]
    unsafe { std::arch::x86_64::_mm_lfence() };
    #[cfg(target_arch = "x86")]
    unsafe { std::arch::x86::_mm_lfence() };
}

fn parse_args(default_nruns: usize) -> (usize, bool) {
    let mut nruns = default_nruns;
    let mut show_histogram = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--nruns" {
            if let Some(n) = args.next() {
                nruns = n.parse().expect("`--nruns` expects a positive integer");
            } else {
                panic!("missing value after `--nruns`");
            }
        } else if arg == "--histogram" {
            show_histogram = true;
        }
    }
    (nruns, show_histogram)
}

fn print_histogram(samples: &[u64], label: &str) {
    if samples.is_empty() {
        return;
    }
    
    // Calculate percentiles
    let p90_idx = (samples.len() * 90) / 100;
    let p99_idx = (samples.len() * 99) / 100;
    let p90 = samples[p90_idx];
    let p99 = samples[p99_idx];
    
    // Separate main distribution from outliers
    let main_samples: Vec<u64> = samples.iter().copied().filter(|&x| x <= p90).collect();
    let p90_p99_count = samples.iter().filter(|&&x| x > p90 && x <= p99).count();
    let p99_plus_count = samples.iter().filter(|&&x| x > p99).count();
    
    if main_samples.is_empty() {
        return;
    }
    
    let min = *main_samples.iter().min().unwrap();
    let max = *main_samples.iter().max().unwrap();
    
    // Calculate nice bin width (round to 1000)
    let range = max - min;
    const NBINS: usize = 40;
    let raw_bin_width = range as f64 / NBINS as f64;
    let bin_width = ((raw_bin_width / 1000.0).ceil() * 1000.0) as u64;
    
    // Round min down to nearest 1000
    let bin_start = (min / 1000) * 1000;
    
    // Calculate actual number of bins needed
    let nbins_actual = ((max - bin_start) / bin_width + 1) as usize;
    let mut bins = vec![0usize; nbins_actual];
    
    for &sample in &main_samples {
        if sample >= bin_start {
            let bin_idx = ((sample - bin_start) / bin_width) as usize;
            if bin_idx < bins.len() {
                bins[bin_idx] += 1;
            }
        }
    }
    
    let max_count = (*bins.iter().max().unwrap())
        .max(p90_p99_count)
        .max(p99_plus_count);
    const BAR_WIDTH: usize = 75;
    
    println!("\n  Histogram for {label}:");
    
    for (i, &count) in bins.iter().enumerate() {
        let bin_hi = bin_start + (i + 1) as u64 * bin_width;
        let bar_len = if max_count > 0 {
            (count * BAR_WIDTH) / max_count
        } else {
            0
        };
        let bar = "█".repeat(bar_len);
        println!("  {:9}: {:>5} {}", bin_hi, count, bar);
    }
    
    // Show P90-P99 bin
    if p90_p99_count > 0 {
        let bar_len = if max_count > 0 {
            (p90_p99_count * BAR_WIDTH) / max_count
        } else {
            0
        };
        let bar = "█".repeat(bar_len);
        println!("  {:9}: {:>5} {} (P90-P99)", p99, p90_p99_count, bar);
    }
    
    // Show P99+ outlier bin
    if p99_plus_count > 0 {
        let bar_len = if max_count > 0 {
            (p99_plus_count * BAR_WIDTH) / max_count
        } else {
            0
        };
        let bar = "█".repeat(bar_len);
        let max_sample = samples[samples.len() - 1];
        println!("  {:9}: {:>5} {} (>P99)", max_sample, p99_plus_count, bar);
    }
    println!();
}

fn bench_keygen<P: Params>(label: &str, nruns: usize, show_histogram: bool) {
    let mut pk = vec![0u8; P::PK_LEN];
    let mut sk = vec![0u8; P::SK_LEN];

    // Warmup
    for _ in 0..(nruns / 5) {
        let _ = frodokem_keygen::<P>(&mut pk, &mut sk);
    }

    let mut samples = Vec::with_capacity(nruns);
    for _ in 0..nruns {
        fence();
        let t0 = unsafe { _rdtsc() };
        let _ = frodokem_keygen::<P>(&mut pk, &mut sk);
        fence();
        let t1 = unsafe { _rdtsc() };
        samples.push(t1 - t0);
    }

    samples.sort_unstable();
    let median = samples[nruns / 2];
    let mean = samples.iter().sum::<u64>() as f64 / nruns as f64;
    let variance = samples.iter().map(|&x| {
        let diff = x as f64 - mean;
        diff * diff
    }).sum::<f64>() / nruns as f64;
    let std_dev = variance.sqrt();
    let std_dev_pct = (std_dev / mean * 100.0) as u64;
    println!("{label:20}: {median:9} cycles (median), {mean:9.0} ± {std_dev_pct:2}% (mean ± σ, {nruns} runs)");
    
    if show_histogram {
        print_histogram(&samples, label);
    }
}

fn bench_encaps<P: Params>(label: &str, nruns: usize, show_histogram: bool) {
    let pk = vec![0u8; P::PK_LEN];
    let mut ct = vec![0u8; P::CT_LEN];
    let mut ss = vec![0u8; P::SS_LEN];

    // Warmup
    for _ in 0..10 {
        let _ = frodokem_encaps::<P>(&mut ct, &mut ss, &pk);
    }

    let mut samples = Vec::with_capacity(nruns);
    for _ in 0..nruns {
        fence();
        let t0 = unsafe { _rdtsc() };
        let _ = frodokem_encaps::<P>(&mut ct, &mut ss, &pk);
        fence();
        let t1 = unsafe { _rdtsc() };
        samples.push(t1 - t0);
    }

    samples.sort_unstable();
    let median = samples[nruns / 2];
    let mean = samples.iter().sum::<u64>() as f64 / nruns as f64;
    let variance = samples.iter().map(|&x| {
        let diff = x as f64 - mean;
        diff * diff
    }).sum::<f64>() / nruns as f64;
    let std_dev = variance.sqrt();
    let std_dev_pct = (std_dev / mean * 100.0) as u64;
    println!("{label:20}: {median:9} cycles (median), {mean:9.0} ± {std_dev_pct:2}% (mean ± σ, {nruns} runs)");
    
    if show_histogram {
        print_histogram(&samples, label);
    }
}

fn bench_decaps<P: Params>(label: &str, nruns: usize, show_histogram: bool) {
    let sk = vec![0u8; P::SK_LEN];
    let ct = vec![0u8; P::CT_LEN];
    let mut ss = vec![0u8; P::SS_LEN];

    // Warmup
    for _ in 0..nruns/10 {
        let _ = frodokem_decaps::<P>(&mut ss, &ct, &sk);
    }

    let mut samples = Vec::with_capacity(nruns);
    for _ in 0..nruns {
        fence();
        let t0 = unsafe { _rdtsc() };
        let _ = frodokem_decaps::<P>(&mut ss, &ct, &sk);
        fence();
        let t1 = unsafe { _rdtsc() };
        samples.push(t1 - t0);
    }

    samples.sort_unstable();
    let median = samples[nruns / 2];
    let mean = samples.iter().sum::<u64>() as f64 / nruns as f64;
    let variance = samples.iter().map(|&x| {
        let diff = x as f64 - mean;
        diff * diff
    }).sum::<f64>() / nruns as f64;
    let std_dev = variance.sqrt();
    let std_dev_pct = (std_dev / mean * 100.0) as u64;
    println!("{label:20}: {median:9} cycles (median), {mean:9.0} ± {std_dev_pct:2}% (mean ± σ, {nruns} runs)");
    
    if show_histogram {
        print_histogram(&samples, label);
    }
}

fn main() {
    let (nruns, show_histogram) = parse_args(1000);

    print!("--- FrodoKEM benchmark [aes]");
    if let Some(flags) = option_env!("RUSTFLAGS") {
        print!(" [RUSTFLAGS: {}]", flags);
    }
    println!(" ---");
    
    bench_keygen::<Frodo640>("FrodoKEM-640 keygen", nruns, show_histogram);
    bench_encaps::<Frodo640>("FrodoKEM-640 encaps", nruns, show_histogram);
    bench_decaps::<Frodo640>("FrodoKEM-640 decaps", nruns, show_histogram);
    println!("----------------------------------------");
    bench_keygen::<Frodo976>("FrodoKEM-976 keygen", nruns, show_histogram);
    bench_encaps::<Frodo976>("FrodoKEM-976 encaps", nruns, show_histogram);
    bench_decaps::<Frodo976>("FrodoKEM-976 decaps", nruns, show_histogram);
    println!("----------------------------------------");
    bench_keygen::<Frodo1344>("FrodoKEM-1344 keygen", nruns, show_histogram);
    bench_encaps::<Frodo1344>("FrodoKEM-1344 encaps", nruns, show_histogram);
    bench_decaps::<Frodo1344>("FrodoKEM-1344 decaps", nruns, show_histogram);
}
