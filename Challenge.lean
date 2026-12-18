/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Palomar Challenge: Repunit Bound for Zeroless Multiples (`ZerolessMultipleExtremalBounds`) -/
@[expose] public section
namespace ZerolessMultipleExtremalBounds

/-- Positive integer with no digit `0` in base `b`. -/
def Zeroless (b m : ℕ) : Prop := 0 < m ∧ 0 ∉ Nat.digits b m
/-- `k` is the least positive multiplier `k` with `k * n` zeroless in base `b`. -/
def IsMinZerolessMult (b n k : ℕ) : Prop :=
  0 < k ∧ Zeroless b (k * n) ∧ ∀ k', 0 < k' → Zeroless b (k' * n) → k ≤ k'
/-- Base-`b` repunit `R_j = ∑_{i < j} b^i` (`j` digits equal to `1`). -/
def repunit (b j : ℕ) : ℕ := ∑ i ∈ Finset.range j, b ^ i
/-- Property `C(b)` at `n`: `(b - 1) Z_b(n) + 2 ≤ n`, with equality iff `n = b^j + 1`. -/
def HoldsC (b n : ℕ) : Prop :=
  ∃ k, IsMinZerolessMult b n k ∧ (b - 1) * k + 2 ≤ n ∧
    ((b - 1) * k + 2 = n ↔ ∃ j, 1 ≤ j ∧ n = b ^ j + 1)
/-- Every length-`g` window of `ds` has sum in `[1, b - 1]`, with `1 ≤ g < ds.length`. -/
def WindowAdmissible (b g : ℕ) (ds : List ℕ) : Prop :=
  1 ≤ g ∧ g < ds.length ∧
    ∀ i, i + g ≤ ds.length → 1 ≤ ((ds.drop i).take g).sum ∧ ((ds.drop i).take g).sum ≤ b - 1

theorem exists_zeroless_multiple (b n : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hndvd : ¬ b ∣ n) :
    ∃ k, IsMinZerolessMult b n k ∧ (Nat.digits b (k * n)).length ≤ n := by sorry

theorem repunit_family_min_mult (b j a : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (ha1 : 1 ≤ a) (hab : a < b) :
    IsMinZerolessMult b (a * b ^ j + 1) (repunit b j) := by sorry

theorem window_theorem (b n g : ℕ) (hb : 2 ≤ b) (hn : b < n) (hndvd : ¬ b ∣ n)
    (hw : WindowAdmissible b g (Nat.digits b n)) :
    Zeroless b (repunit b g * n) ∧ HoldsC b n := by sorry

theorem holdsC_of_zeroless (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hz : Zeroless b n) :
    HoldsC b n := by sorry

theorem holdsC_lt_cube (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hcube : n < b ^ 3) (hndvd : ¬ b ∣ n) :
    HoldsC b n := by sorry

theorem holdsC_two_nonzero_digits (b j A C : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j)
    (hA1 : 1 ≤ A) (hAb : A < b) (hC1 : 1 ≤ C) (hCb : C < b) : HoldsC b (A * b ^ j + C) := by sorry

theorem holdsC_digit_sum_le (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hndvd : ¬ b ∣ n)
    (hsum : (Nat.digits b n).sum ≤ b - 1) : HoldsC b n := by sorry

theorem base2_criterion (n : ℕ) (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n) :
    let t := orderOf (2 : ZMod n)
    0 < t ∧ n ∣ 2 ^ t - 1 ∧ (∀ k, IsMinZerolessMult 2 n k ↔ k * n = 2 ^ t - 1) ∧
      (HoldsC 2 n ↔ 2 ^ t ≤ (n - 1) ^ 2) := by sorry

theorem base2_least_failure :
    (∀ n, 2 < n → n < 11 → ¬ 2 ∣ n → HoldsC 2 n) ∧ ¬ HoldsC 2 11 ∧ IsMinZerolessMult 2 11 93 := by sorry

theorem base3_least_failure :
    (∀ n, 3 < n → n < 2362 → ¬ 3 ∣ n → HoldsC 3 n) ∧ ¬ HoldsC 3 2362 ∧ IsMinZerolessMult 3 2362 1324 := by sorry

theorem base3_infinite_failures (t : ℕ) :
    ∃ n, 7 * n = 3 ^ (6 * t + 9) + 1 ∧ 3 < n ∧ ¬ 3 ∣ n ∧
      (∀ k, 0 < k → k < 7 * 3 ^ (6 * t + 5) → ¬ Zeroless 3 (k * n)) ∧ ¬ HoldsC 3 n := by sorry

theorem divisor_family_cantor_gap (b j d n m r : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (hd : 2 ≤ d)
    (hdn : d * n = b ^ j + 1) (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrd : r < d)
    (hcap : (b - 1) * (d * m + r) + 2 ≤ n) (hz : Zeroless b ((d * m + r) * n)) :
    ∃ digit : ℕ → ℕ, ∃ x : ℝ, (∀ i, 1 ≤ digit i ∧ digit i < b) ∧
      HasSum (fun i => (digit i : ℝ) / (b : ℝ) ^ (i + 1)) x ∧ 0 < x - (r : ℝ) / d ∧
      x - (r : ℝ) / d = (((d * m + r : ℕ) : ℝ) / d + 1 / (b - 1 : ℝ)) / (b ^ j : ℝ) ∧
      x - (r : ℝ) / d ≤ (1 + ((d - 1 : ℝ) ^ 2) / (b ^ j : ℝ)) / ((b - 1 : ℝ) * (d : ℝ) ^ 2) := by sorry

end ZerolessMultipleExtremalBounds
