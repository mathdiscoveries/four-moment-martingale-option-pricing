# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic computation, verification, and figure generator for this preprint. | Sections 3, 4, 5 | 13 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Real-market evaluation across 127 trading days (2022-07-01 to 2022-12-30) of HistoricalData.net equity/index option chains (European index SPX and SPXW, where finite-strike BKM estimates still involve discrete quadrature and strike truncation; American equity/ETF SPY, TSLA, and KO, where BKM integrals serve as European-formula moment proxies without de-Americanization; 1,499,877 held-out calls cross-strike [954,589 European index, 545,288 American equity/ETF] across 19,469 retained alternating even/odd half-chain folds [SPX 3,677, SPXW 6,779, SPY 6,115, TSLA 2,463, KO 435], with each half-chain of >=20-quote chains filtered independently on near-ATM parity, [0.90, 1.10] moneyness span, and linear-strike BKM variance 1e-5 < v <= 2.5 so chains retain 0, 1, or 2 folds while all models are scored on identical held-out contracts per retained fold [pre-filter eligible-chain and dropped-fold counts are not stored in deposited real_market_results.json]; 792,067 deep-wing calls; 1,530,436 next-day out-of-time calls; 1,247,845 delta-hedging contracts; 11,051 cone chains partitioned into 1,799 SV+Shift feasible, 9,238 in-cone outside SV+Shift, and 14 empirical non-Hamburger rows plotted at original estimates and projected onto the cone boundary when pricing): uncalibrated M2GM-Reg (no smile-parameter optimization) cuts Protocol 1 held-out strike RMSE by +35.8% overall (+37.7% European index, +32.9% American equity/ETF; Diebold-Mariano t = 31.31 on daily pooled-RMSE differentials with lag-5 Bartlett Newey-West HAC variance; 0 grid arbitrage vs 1,095,799 raw JMN) vs BS-ATM. In Protocol 3 next-day out-of-time evaluation (zero multi-strike smile optimization), pairing day-t standardized (s_t, ek_t) with day-(t+1) scalar (F_{t+1}, D_{t+1}, v_{ATM,t+1}), deposited real_market_results.json records three archived variance rules for (v, s_t v^{3/2}, (ek_t + 3)v^2) (accepted as deposited upstream empirical aggregates rather than re-solved in compute.py): 1-D scalar ATM variance match (M2GM-Reg, matching C_{BS}(1,1; v_{ATM,t+1}) per chain) cuts RMSE by +53.5% European index / +41.4% all five (126/126 aggregate trading days improved; 0 grid arbitrage vs 876,952 raw JMN), purely closed-form ratio scaling (M2GM-Reg-Ratio, v_{ratio} = v_{ATM,t+1}(v_t/v_{ATM,t})) cuts RMSE by +50.3% European index / +41.9% all five, and direct plug-in (M2GM-Reg-NaiveVATM, v = v_{ATM,t+1}) yields signed RMSE reductions of -56.4% European index / -67.7% all five (higher RMSE than BS-ATM), with zero static arbitrage violations under the specified forward-normalized grid counter (bounds 1e-8, slopes > 1e-8 or < -1 - 1e-7, convexity < -1e-7) across the P1/P2A/P3 strike grids. | by the program, not in Lean | `paper/compute.py` |
| Out-of-class numerical evaluation across 10 synthetic benchmark groups (958 instances, 58,438 contracts; 61 log-spaced strikes exp(linspace(-3.5*sqrt(v), 3.0*sqrt(v), 61)) per instance: 3 Pillar 1 terminal-mixture families plus 7 external benchmark groups spanning 6 named continuous-time model families, with two Kou regimes [Kou Mixed Skew and Kou Pos-Skew]; SABR beta=0.5, rho=-0.7 simulated via 80,000 80-step antithetic Milstein paths with per-step zero clamp F = max(F_next, 0), rejecting draws with more than a fraction 10^-4 of the terminal paths (more than 8 of 80,000) at <= 10^-8 [45/105 attempts rejected], flooring surviving paths at 10^-8 and mean-renormalizing F/mean(F), with 17/60 accepted draws having >= 1 floored path [51/4,800,000 = 0.0011% total, max 8 per draw], all derived live in compute.py from checksummed data/sabr_boundary_diagnostics.json, computing both finite sample log-return central moments and call payoffs from that identical floored-forward sample rather than an unconditioned absorbed population-moment comparison): M2GM-Reg wins 608/608 out-of-class draws across all 7 external benchmark groups (61-strike benchmark-grid max-error ratio <= 0.983 outward-rounded; +71.5% 7-group pooled over 608 instances; +70.3% 6-group slice over 508 instances excluding Kou Pos-Skew; +65.5% pooled across all 10 groups vs -355.4% for JMN-Rep) with 0 grid arbitrage violations under the specified forward-normalized grid counter (bounds 1e-8, slopes > 1e-8 or < -1 - 1e-7, convexity < -1e-7), while recording observed rounded 61-strike grid max-error ratio 1.393 (<= 1.394 outward-rounded) on the synthetic multiScaleMeasure box (108/125 [86.4%] max-error wins and 17/125 max-error losses >= 1.0 vs 110/125 [88.0%] RMSE wins and 15/125 RMSE losses, replayed live in compute.py; M2GM-SVShift attains 0.312 on the same grid). Live 68-case 60-digit mpmath checks under exact IEEE-754 binary64 lifts inside mp.workdps(60) confirm parity < 10^-15 against a high-precision implementation of the formulas (46 float64 component constructions, 13 inputs dispatching internally to the production mpmath path, and 9 two-atom boundary dispatches; separating 6 exact binary64 boundary triples from 6 near-boundary/projection triples). | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, mpmath, numpy.

## Data that is not here

We may not pass these files on. The programs that read them were run with them and stop without them.

- `data/example_spx_smile.json`, not in this folder: one option chain (SPX, October 12, 2022) from the data set options_sample_2022H2.zip of HistoricalData.net
- `data/real_market_cone_chains.csv`, not in this folder: values for each option chain, computed from the same data set

A folder that the paper names is here inside `paper/`: `data/` is `paper/data/`.

The paper also names files that are not here. Not complete, or not here at all: `data/`.

These files belong to the edition 2026-12-27-v9 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6e36608317a3d648972373622e18edb33e93358dcc54f2254a4a0862592921b1`; of this copy: `ce5860c4866146fd5b4f9ca3fb6db50db6438d3878fdb5094f70027d8c6103d7`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
