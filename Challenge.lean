/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 David H. Silver.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Lonely runner conjecture up to ten runners: Palomar challenge surface

Statement-only module (`<= 100` lines, importing Lean core and Mathlib only).
Every theorem declared here is proved unconditionally in `Solution.lean` using only the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx` and zero
`Lean.ofReduceBool` (`native_decide`).

Includes:
1. Finite-set positive-integer statements `LonelyRunner.lrc_five` through `LonelyRunner.lrc_nine`
   (`5 <= m <= 9` nonzero positive integer speeds, i.e., 6 through 10 total runners including the
   stationary runner at speed `0`) together with `LonelyRunner.hypH_ten` (`forall m < 10, LRC m`).
2. Verbatim reproductions of `LonelyRunnerConjecture.deltaTuple`, `LonelyRunnerConjecture.deltaGap`,
   `LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_five_runners` (`1 <= n <= 4`),
   and `LonelyRunnerConjecture.lonely_runner_conjecture.variants.up_to_ten_runners` (`1 <= n <= 9`)
   over distinct nonzero signed integer velocities `Fin n ↪ ℤ` on `AddCircle (1 : ℝ)`, matching
   `FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean` in `google-deepmind/formal-conjectures`.
-/

@[expose] public section

namespace LonelyRunner

/-- `‖x‖`: distance from the real number `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

/-- `LRC m`: for every finite set `s : Finset ℕ` of `m` distinct positive integer speeds
(`s.card = m` and `∀ a ∈ s, 0 < a`), there exists a real time `t` such that
`1 / (m + 1) ≤ dist1 (t * a)` for every `a ∈ s`. -/
def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- `HypH K`: `LRC m` holds for every natural number `m < K`. -/
def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

/-- **Six lonely runners (`m = 5` distinct positive integer speeds).** -/
theorem lrc_five : LRC 5 := by sorry

/-- **Seven lonely runners (`m = 6` distinct positive integer speeds).** -/
theorem lrc_six : LRC 6 := by sorry

/-- **Eight lonely runners (`m = 7` distinct positive integer speeds).** -/
theorem lrc_seven : LRC 7 := by sorry

/-- **Nine lonely runners (`m = 8` distinct positive integer speeds).** -/
theorem lrc_eight : LRC 8 := by sorry

/-- **Ten lonely runners (`m = 9` distinct positive integer speeds).** -/
theorem lrc_nine : LRC 9 := by sorry

/-- **All runner counts up to ten (`∀ m < 10, LRC m`).** -/
theorem hypH_ten : HypH 10 := by sorry

end LonelyRunner

namespace LonelyRunnerConjecture

/--
For an $n$-tuple of distinct integer velocities $v_1,\dots,v_n$,
`deltaTuple v` is the maximal value of $\min_i \|t v_i\|_{\mathbb{R}/\mathbb{Z}}$ over time.
-/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/--
The $n$th *gap of loneliness* $\delta_n$: the infimum of `deltaTuple`
over all $n$-tuples of distinct nonzero integer velocities.
-/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

/--
**Up to five runners (`1 ≤ n ≤ 4` nonzero speeds; Betke and Wills 1972, Cusick 1973,
Bienia et al. 1998).**
-/
theorem lonely_runner_conjecture.variants.up_to_five_runners (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 4) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by sorry

/--
**Up to ten runners (`1 ≤ n ≤ 9` nonzero speeds).**
For every $1 \le n \le 9$, the $n$th gap of loneliness satisfies $\delta_n \ge \frac{1}{n + 1}$.
-/
theorem lonely_runner_conjecture.variants.up_to_ten_runners (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 9) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by sorry

end LonelyRunnerConjecture
