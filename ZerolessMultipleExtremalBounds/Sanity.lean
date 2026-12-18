/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Definition Tests (`ZerolessMultipleExtremalBounds.Sanity`)

Provides explicit `∃ …, True` hypothesis-satisfiability witnesses for all 10 binder-bearing
compared theorems of `Challenge.lean` (`base2_least_failure` and `base3_least_failure` have
zero leading binders), plus affirmative and negative kernel-checked tests of every definition
(`Zeroless`, `IsMinZerolessMult`, `repunit`, `HoldsC`, `WindowAdmissible`).
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

/-! ### Hypothesis-satisfiability witnesses for all 10 binder-bearing compared theorems -/

theorem exists_zeroless_multiple_nonvacuous :
    ∃ b n : ℕ, ∃ _ : 2 ≤ b, ∃ _ : 1 ≤ n, ∃ _ : ¬ b ∣ n, True :=
  ⟨4, 17, by decide, by decide, by decide, trivial⟩

theorem repunit_family_min_mult_nonvacuous :
    ∃ b j a : ℕ, ∃ _ : 2 ≤ b, ∃ _ : 1 ≤ j, ∃ _ : 1 ≤ a, ∃ _ : a < b, True :=
  ⟨4, 2, 1, by decide, by decide, by decide, by decide, trivial⟩

theorem window_theorem_nonvacuous :
    ∃ b n g : ℕ, ∃ _ : 2 ≤ b, ∃ _ : b < n, ∃ _ : ¬ b ∣ n,
      ∃ _ : WindowAdmissible b g (Nat.digits b n), True := by
  refine ⟨4, 17, 2, by decide, by decide, by decide, ?_, trivial⟩
  have hdig : Nat.digits 4 17 = [1, 0, 1] := by decide
  rw [hdig]
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have hi' : i ≤ 1 := by
    simp only [List.length_cons, List.length_nil] at hi
    omega
  interval_cases i <;> decide

theorem holdsC_of_zeroless_nonvacuous :
    ∃ b n : ℕ, ∃ _ : 2 ≤ b, ∃ _ : b < n, ∃ _ : Zeroless b n, True :=
  ⟨4, 5, by decide, by decide, ⟨by decide, by decide⟩, trivial⟩

theorem holdsC_lt_cube_nonvacuous :
    ∃ b n : ℕ, ∃ _ : 2 ≤ b, ∃ _ : b < n, ∃ _ : n < b ^ 3, ∃ _ : ¬ b ∣ n, True :=
  ⟨4, 17, by decide, by decide, by decide, by decide, trivial⟩

theorem holdsC_two_nonzero_digits_nonvacuous :
    ∃ b j A C : ℕ, ∃ _ : 2 ≤ b, ∃ _ : 1 ≤ j, ∃ _ : 1 ≤ A, ∃ _ : A < b,
      ∃ _ : 1 ≤ C, ∃ _ : C < b, True :=
  ⟨4, 2, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem holdsC_digit_sum_le_nonvacuous :
    ∃ b n : ℕ, ∃ _ : 2 ≤ b, ∃ _ : b < n, ∃ _ : ¬ b ∣ n,
      ∃ _ : (Nat.digits b n).sum ≤ b - 1, True :=
  ⟨4, 17, by decide, by decide, by decide, by decide, trivial⟩

theorem base2_criterion_nonvacuous :
    ∃ n : ℕ, ∃ _ : 3 ≤ n, ∃ _ : ¬ 2 ∣ n, True :=
  ⟨11, by decide, by decide, trivial⟩

theorem base3_infinite_failures_nonvacuous :
    ∃ _ : ℕ, True :=
  ⟨0, trivial⟩

theorem divisor_family_cantor_gap_nonvacuous :
    ∃ b j d n m r : ℕ, ∃ _ : 2 ≤ b, ∃ _ : 1 ≤ j, ∃ _ : 2 ≤ d, ∃ _ : d * n = b ^ j + 1,
      ∃ _ : 1 ≤ m, ∃ _ : 1 ≤ r, ∃ _ : r < d, ∃ _ : (b - 1) * (d * m + r) + 2 ≤ n,
      ∃ _ : Zeroless b ((d * m + r) * n), True := by
  -- b = 4, j = 4, b^j + 1 = 257? Use b = 4, j = 3: 4^3 + 1 = 65 = 5 * 13; d = 5, n = 13:
  -- m = 1, r = 1: k = 6 > (13-2)/3 = 3. Use b = 4, j = 5: 4^5 + 1 = 1025 = 5 * 205; d = 5, n = 205.
  -- Wait: k = 5 * 1 + 1 = 6, 3 * 6 + 2 = 20 ≤ 205, 6 * 205 = 1230 = 103032_4 (has 0).
  -- Try m = 1, r = 2: k = 7, 7 * 205 = 1435 = 112123_4 (zeroless!), 3 * 7 + 2 = 23 ≤ 205!
  refine ⟨4, 5, 5, 205, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ⟨by decide, by decide⟩, trivial⟩

/-! ### Affirmative and negative tests of every Challenge definition -/

theorem sanity_zeroless_17_base4_false : ¬ Zeroless 4 17 := by
  intro h
  have h0 : 0 ∈ Nat.digits 4 17 := by decide
  exact h.2 h0

theorem sanity_zeroless_85_base4_true : Zeroless 4 85 :=
  ⟨by decide, by decide⟩

theorem sanity_zeroless_zero_false : ¬ Zeroless 4 0 := by
  intro h; have := h.1; omega

theorem sanity_repunit_4_2 : repunit 4 2 = 5 := by decide

theorem sanity_repunit_4_2_ne_4 : repunit 4 2 ≠ 4 := by decide

theorem sanity_isMinZerolessMult_4_17_5 : IsMinZerolessMult 4 17 5 := by
  have h := repunit_family_min_mult 4 2 1 (by decide) (by decide) (by decide) (by decide)
  rw [sanity_repunit_4_2] at h
  simpa using h

theorem sanity_isMinZerolessMult_4_17_not_4 : ¬ IsMinZerolessMult 4 17 4 := by
  intro h
  have h5 := sanity_isMinZerolessMult_4_17_5
  have := isMinZerolessMult_unique h h5
  omega

theorem sanity_windowAdmissible_4_2_17 : WindowAdmissible 4 2 (Nat.digits 4 17) := by
  have hdig : Nat.digits 4 17 = [1, 0, 1] := by decide
  rw [hdig]
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have hi' : i ≤ 1 := by
    simp only [List.length_cons, List.length_nil] at hi
    omega
  interval_cases i <;> decide

theorem sanity_holdsC_4_17 : HoldsC 4 17 :=
  holdsC_lt_cube 4 17 (by decide) (by decide) (by decide) (by decide)

theorem sanity_not_holdsC_2_11 : ¬ HoldsC 2 11 :=
  base2_least_failure.2.1

theorem sanity_windowAdmissible_false_zero_run :
    ¬ WindowAdmissible 4 1 (Nat.digits 4 17) := by
  intro h
  have hdig : Nat.digits 4 17 = [1, 0, 1] := by decide
  rw [hdig] at h
  have h1 := (h.2.2 1 (by decide)).1
  have : (([1, 0, 1].drop 1).take 1).sum = 0 := by decide
  omega

end ZerolessMultipleExtremalBounds
