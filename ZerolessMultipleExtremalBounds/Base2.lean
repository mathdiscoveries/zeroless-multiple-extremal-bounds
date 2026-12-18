/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds.RepunitAndWindow

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Theorem 3: Exact Base-2 Criterion and Least Failure `n = 11` (`ZerolessMultipleExtremalBounds.Base2`)

Proves:
- `base2_criterion`: for odd `n ≥ 3` with `t = orderOf (2 : ZMod n)`, `0 < t`, `n ∣ 2^t - 1`,
  `IsMinZerolessMult 2 n k ↔ k * n = 2^t - 1`, and `HoldsC 2 n ↔ 2^t ≤ (n - 1)^2`.
- `base2_least_failure`: `C(2)` holds for all odd `2 < n < 11`, fails at `n = 11`, and `Z_2(11) = 93`.
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

theorem zeroless_base2_iff (m : ℕ) :
    Zeroless 2 m ↔ ∃ r, 1 ≤ r ∧ m = 2 ^ r - 1 := by
  constructor
  · rintro ⟨hm, h0⟩
    set l := Nat.digits 2 m
    have hne : l ≠ [] := by
      intro h
      have hof : Nat.ofDigits 2 l = m := Nat.ofDigits_digits 2 m
      rw [h] at hof
      simp [Nat.ofDigits] at hof
      omega
    have hall1 : ∀ d ∈ l, d = 1 := by
      intro d hd
      have hlt : d < 2 := Nat.digits_lt_base (by omega) hd
      have hne0 : d ≠ 0 := fun h => h0 (h ▸ hd)
      omega
    have hrep : l = List.replicate l.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
    refine ⟨l.length, List.length_pos_iff.mpr hne, ?_⟩
    have hm_eq : m = repunit 2 l.length := by
      have hof : Nat.ofDigits 2 l = m := Nat.ofDigits_digits 2 m
      rw [hrep, ofDigits_replicate, one_mul] at hof
      exact hof.symm
    have h2 := mul_sub_one_repunit 2 l.length (by omega)
    omega
  · rintro ⟨r, hr, rfl⟩
    have hrep : 2 ^ r - 1 = repunit 2 r := by
      have := mul_sub_one_repunit 2 r (by omega)
      omega
    rw [hrep]
    have hdig : Nat.digits 2 (repunit 2 r) = List.replicate r 1 := by
      simpa using digits_mul_repunit (b := 2) (j := r) (a := 1) (by omega) hr le_rfl (by omega)
    refine ⟨repunit_pos 2 r hr, ?_⟩
    rw [hdig, List.mem_replicate]
    omega

private theorem dvd_two_pow_sub_one_iff_zmod (n r : ℕ) :
    n ∣ 2 ^ r - 1 ↔ (2 : ZMod n) ^ r = 1 := by
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero]

private theorem orderOf_two_pos (n : ℕ) (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n) :
    0 < orderOf (2 : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have hcop : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  have hfin : IsOfFinOrder hu.unit := isOfFinOrder_of_finite hu.unit
  rw [orderOf_pos_iff]
  rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
  obtain ⟨k, hk0, hku⟩ := hfin
  refine ⟨k, hk0, ?_⟩
  have hcoe := congrArg Units.val hku
  simpa using hcoe

/-- **Theorem 3 (Base-2 criterion):** For odd `n ≥ 3`, letting `t = orderOf (2 : ZMod n)`,
`0 < t`, `n ∣ 2^t - 1`, `IsMinZerolessMult 2 n k ↔ k * n = 2^t - 1`, and
`HoldsC 2 n ↔ 2^t ≤ (n - 1)^2`. -/
theorem base2_criterion (n : ℕ) (hn : 3 ≤ n) (hodd : ¬ 2 ∣ n) :
    let t := orderOf (2 : ZMod n)
    0 < t ∧ n ∣ 2 ^ t - 1 ∧ (∀ k, IsMinZerolessMult 2 n k ↔ k * n = 2 ^ t - 1) ∧
      (HoldsC 2 n ↔ 2 ^ t ≤ (n - 1) ^ 2) := by
  intro t
  have ht_pos : 0 < t := orderOf_two_pos n hn hodd
  have ht_dvd : n ∣ 2 ^ t - 1 :=
    (dvd_two_pow_sub_one_iff_zmod n t).mpr (pow_orderOf_eq_one (2 : ZMod n))
  set k0 := (2 ^ t - 1) / n
  have hk0_mul : k0 * n = 2 ^ t - 1 := Nat.div_mul_cancel ht_dvd
  have h2t_ge : 2 ≤ 2 ^ t := le_trans (by simp) (Nat.pow_le_pow_right (by omega) ht_pos)
  have hk0_pos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · rw [h, zero_mul] at hk0_mul; omega
    · exact h
  have hk0_z : Zeroless 2 (k0 * n) :=
    (zeroless_base2_iff _).mpr ⟨t, ht_pos, hk0_mul⟩
  have hk0_min : IsMinZerolessMult 2 n k0 := by
    refine ⟨hk0_pos, hk0_z, ?_⟩
    intro k' hk' hz'
    obtain ⟨r, hr, hkr⟩ := (zeroless_base2_iff _).mp hz'
    have hndvd_r : n ∣ 2 ^ r - 1 := ⟨k', by rw [← hkr, mul_comm]⟩
    have hpow_r : (2 : ZMod n) ^ r = 1 := (dvd_two_pow_sub_one_iff_zmod n r).mp hndvd_r
    have htdvd_r : t ∣ r := orderOf_dvd_of_pow_eq_one hpow_r
    have htr : t ≤ r := Nat.le_of_dvd hr htdvd_r
    have hpow_le : 2 ^ t ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) htr
    have hmul_le : k0 * n ≤ k' * n := by rw [hk0_mul, hkr]; omega
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
  have hmin_iff : ∀ k, IsMinZerolessMult 2 n k ↔ k * n = 2 ^ t - 1 := by
    intro k
    constructor
    · intro hk
      have hkeq : k = k0 := isMinZerolessMult_unique hk hk0_min
      rw [hkeq, hk0_mul]
    · intro hkmul
      have hkeq : k = k0 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (hkmul.trans hk0_mul.symm)
      rwa [hkeq]
  have hsq : (n - 1) ^ 2 + 2 * n = n * n + 1 := by
    zify [show 1 ≤ n by omega]
    ring
  have hineq_iff : k0 + 2 ≤ n ↔ 2 ^ t ≤ (n - 1) ^ 2 := by
    constructor
    · intro h
      have h1 : (k0 + 2) * n ≤ n * n := Nat.mul_le_mul_right n h
      rw [add_mul, hk0_mul] at h1
      omega
    · intro h
      have h1 : (k0 + 2) * n ≤ n * n := by
        rw [add_mul, hk0_mul]
        omega
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have heq_iff : k0 + 2 = n ↔ 2 ^ t = (n - 1) ^ 2 := by
    constructor
    · intro h
      have h1 : (k0 + 2) * n = n * n := congrArg (· * n) h
      rw [add_mul, hk0_mul] at h1
      omega
    · intro h
      have h1 : (k0 + 2) * n = n * n := by
        rw [add_mul, hk0_mul]
        omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) h1
  refine ⟨ht_pos, ht_dvd, hmin_iff, ?_⟩
  constructor
  · rintro ⟨k, hk, hle, _⟩
    have hkeq : k = k0 := isMinZerolessMult_unique hk hk0_min
    subst hkeq
    simp only [Nat.reduceSub, one_mul] at hle
    exact hineq_iff.mp hle
  · intro hle
    refine ⟨k0, hk0_min, by simpa using hineq_iff.mpr hle, ?_⟩
    simp only [Nat.reduceSub, one_mul]
    constructor
    · intro heq
      have h2t_eq : 2 ^ t = (n - 1) ^ 2 := heq_iff.mp heq
      have hdvd_pow : (n - 1) ∣ 2 ^ t := by
        rw [h2t_eq, sq]
        exact dvd_mul_right _ _
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
      have hj1 : 1 ≤ j := by
        cases j with
        | zero => simp at hj_eq; omega
        | succ _ => omega
      exact ⟨j, hj1, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hrep_min := repunit_family_min_mult 2 j 1 (by omega) hj le_rfl (by omega)
      simp only [one_mul] at hrep_min
      have hkeq : k0 = repunit 2 j := isMinZerolessMult_unique hk0_min hrep_min
      rw [hkeq]
      have := mul_sub_one_repunit 2 j (by omega)
      omega

/-- **Theorem 3 (Base-2 least failure):** `C(2)` holds for every odd `2 < n < 11`, fails at
`n = 11`, and `Z_2(11) = 93`. -/
theorem base2_least_failure :
    (∀ n, 2 < n → n < 11 → ¬ 2 ∣ n → HoldsC 2 n) ∧ ¬ HoldsC 2 11 ∧ IsMinZerolessMult 2 11 93 := by
  have hmin11 : IsMinZerolessMult 2 11 93 := by
    refine ⟨by decide, (zeroless_base2_iff _).mpr ⟨10, by decide, by decide⟩, ?_⟩
    intro k' hk' hz'
    obtain ⟨r, hr, hkr⟩ := (zeroless_base2_iff _).mp hz'
    by_contra hlt
    push Not at hlt
    have hmul_lt : 2 ^ r - 1 < 2 ^ 10 - 1 := by omega
    have hr_lt : r < 10 := by
      by_contra hr10
      push Not at hr10
      have : 2 ^ 10 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr10
      omega
    have hdvd11 : 11 ∣ 2 ^ r - 1 := ⟨k', by rw [← hkr, mul_comm]⟩
    have hno : ∀ r' < 10, 1 ≤ r' → ¬ 11 ∣ 2 ^ r' - 1 := by decide
    exact hno r hr_lt hr hdvd11
  refine ⟨?_, ?_, hmin11⟩
  · intro n hn2 hn11 hodd
    by_cases hn8 : n < 8
    · exact holdsC_lt_cube 2 n (by omega) hn2 hn8 hodd
    · have hn9 : n = 9 := by omega
      subst hn9
      simpa using holdsC_two_nonzero_digits 2 3 1 1 (by omega) (by omega) le_rfl (by omega)
        le_rfl (by omega)
  · rintro ⟨k, hk, hle, _⟩
    have hkeq : k = 93 := isMinZerolessMult_unique hk hmin11
    subst hkeq
    omega

end ZerolessMultipleExtremalBounds
