# Lonely runner conjecture up to ten runners (Palomar Registry package)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25305946.svg)](https://doi.org/10.5281/zenodo.25305946)

Self-contained Lean 4 (`v4.36.0`) + Mathlib Lake package formatted for mechanical [`leanprover/comparator`](https://github.com/leanprover/comparator) verification in the [Palomar Registry](https://palomar-registry.org/). Every theorem in [`Challenge.lean`](./Challenge.lean) is proved unconditionally in [`Solution.lean`](./Solution.lean) using only `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, and zero external certificate files.

## Relationship to companion Lean developments and `formal-conjectures`

1. **Author's companion archives (`silverdavi/lonely-runner` and `PALOMAR-2026-12-08-000046`).**
   All proof modules in `LonelyRunner/` (26 modules proving `LRC 0` through `LRC 6` and the lattice covolume / sieve infrastructure) and `LRC89/` (1,496 modules proving `LRC 7`, `LRC 8`, `LRC 9`, `HypH 10`, and the `AddCircle (1 : ℝ)` bridge) were developed by the same author (David H. Silver) as part of [github.com/silverdavi/lonely-runner](https://github.com/silverdavi/lonely-runner) ([doi:10.5281/zenodo.24822931](https://doi.org/10.5281/zenodo.24822931) and [doi:10.5281/zenodo.25305946](https://doi.org/10.5281/zenodo.25305946)), building on the author's base-case package [`PALOMAR-2026-12-08-000046`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000046) (`m <= 4`). In this standalone package, multi-line static certificate lists in `LonelyRunner/LRC5.lean` and `LonelyRunner/LRC6.lean` are wrapped below 7,900 physical lines per file, and all 1,413 generated `Init`-only segment modules (`LRC89/LRC7/Segs/P*.lean`, `LRC89/LRC8/Segs/P*.lean`, and `LRC89/LRC9/Segs/P*.lean`, grouped with `Elab.async false` and private segment imports so per-worker peak RSS stays below 850 MB) are committed directly so the entire package compiles from source without external scripts.
2. **Upstream `google-deepmind/formal-conjectures` (`Apache-2.0`).**
   `LonelyRunnerConjecture.deltaTuple`, `LonelyRunnerConjecture.deltaGap`, and `LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_five_runners` in `Challenge.lean` and `LRC89/FormalConjecturesBridge.lean` reproduce the declarations in [`FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean) verbatim under Apache-2.0 attribution, and `up_to_ten_runners` extends the identical `deltaGap` signature to `1 <= n <= 9`.
3. **Prior formalizations and literature.**
   Mathematical proofs for `m <= 9` originate in Betke and Wills (1972), Cusick (1973), Bienia et al. (1998), Bohman, Holzman, and Kleitman (2001), Barajas and Serra (2008), Rosenfeld (2026, `arXiv:2509.14111` and `arXiv:2512.01912`), and Trakulthongchai (2026, `arXiv:2511.22427`), with rational collision covolume bounds in `LRC89/KZBasis.lean` adapted from Allikvere (2026, `arXiv:2609.02604`). Vico Bonfioli independently formalized the eight- and nine-runner cases (`m = 7, 8`) in [`ElVec1o/lonely-runner-eight-and-nine-runners`](https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners) ([doi:10.5281/zenodo.24359604](https://doi.org/10.5281/zenodo.24359604)); zero code is shared, and `lrc_nine` / `up_to_ten_runners` extends unconditional pure-kernel verification to ten runners (`m = 9`).

## Theorems certified by Comparator (`Challenge.lean` / `Solution.lean`)

1. **Finite-set positive-integer formulation (`namespace LonelyRunner`).**
   Let `dist1 (x : ℝ) = |x - round x|` denote distance to the nearest integer, let `LRC m` state that for every finite set `s : Finset ℕ` with `s.card = m` and `∀ a ∈ s, 0 < a` there exists `t : ℝ` such that `1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))` for all `a ∈ s` (`m + 1` total runners including the stationary runner at speed `0`), and let `HypH K` state `∀ m, m < K → LRC m`.
   - `LonelyRunner.lrc_five : LRC 5` (six runners, `LonelyRunner/LRC5.lean`).
   - `LonelyRunner.lrc_six : LRC 6` (seven runners, `LonelyRunner/LRC6.lean`).
   - `LonelyRunner.lrc_seven : LRC 7` (eight runners, `LRC89/LRC7.lean`).
   - `LonelyRunner.lrc_eight : LRC 8` (nine runners, `LRC89/LRC8.lean`).
   - `LonelyRunner.lrc_nine : LRC 9` (ten runners, `LRC89/LRC9.lean`).
   - `LonelyRunner.hypH_ten : HypH 10` (all `0 ≤ m < 10`, i.e., 1 through 10 runners, `LRC89/LRC9.lean`).

2. **Signed-velocity `AddCircle (1 : ℝ)` gap-of-loneliness formulation (`namespace LonelyRunnerConjecture`).**
   For `v : Fin n → ℤ`, `deltaTuple v = sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }`, and `deltaGap n = sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }`.
   - `LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_five_runners`: for every `n : ℕ` with `1 ≤ n` and `n ≤ 4`, `deltaGap n ≥ 1 / ((n : ℝ) + 1)` (`LRC89/FormalConjecturesBridge.lean`).
   - `LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_ten_runners`: for every `n : ℕ` with `1 ≤ n` and `n ≤ 9`, `deltaGap n ≥ 1 / ((n : ℝ) + 1)` (`LRC89/FormalConjecturesBridge.lean`).
   - *Bridge proof:* Given an injective nonzero velocity tuple `v : Fin n ↪ ℤ` (`1 ≤ n ≤ 9`), its distinct positive magnitudes `s = Finset.univ.image (fun i => (v i).natAbs)` satisfy `s.card ≤ n < 10` and `0 < a` for all `a ∈ s`. Applying `hypH_ten` yields `t : ℝ` clearing `1 / (s.card + 1) ≥ 1 / (n + 1)` on `s`; since `dist (z • (t : AddCircle (1 : ℝ))) 0 = dist1 (t * z.natAbs)` and `deltaTuple` is bounded above by `1 / 2` whenever `1 ≤ n`, `1 / (n + 1) ≤ deltaTuple v` holds for every valid `v`, giving `deltaGap n ≥ 1 / (n + 1)`.

## Scope and licensing

Only the unconditional pure-kernel theorems up to ten runners (`m <= 9` / `1 <= n <= 9`) listed above are claimed in this package; the general open lonely runner conjecture and computer-assisted bounds for larger runner counts are outside its scope. Distributed under the [Apache License 2.0](./LICENSE) (covering both the author's formalization modules and the verbatim `LonelyRunnerConjecture` specification surface adapted from `google-deepmind/formal-conjectures`).
