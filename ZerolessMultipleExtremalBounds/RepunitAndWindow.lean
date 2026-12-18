/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds.Defs

import Mathlib.Tactic

/-!
# Theorems 1 & 2 and Corollaries 1–4 (`ZerolessMultipleExtremalBounds.RepunitAndWindow`)

Proves:
- `repunit_family_min_mult` (Theorem 1): `Z_b(a * b^j + 1) = R_j` for `b ≥ 2`, `j ≥ 1`, `1 ≤ a < b`.
- `window_theorem` (Theorem 2): carry-free window-sum criterion (`b ≥ 2`, `n > b`, `¬ b ∣ n`) for `Zeroless b (R_g * n)` and `HoldsC b n`.
- `holdsC_of_zeroless` (Corollary 1), `holdsC_lt_cube` (Corollary 2),
  `holdsC_two_nonzero_digits` (Corollary 3), `holdsC_digit_sum_le` (Corollary 4).
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

/-- **Theorem 1 (Repunit family):** For `b ≥ 2`, `j ≥ 1`, and `1 ≤ a < b`, the least positive
multiplier `k` with `k * (a * b^j + 1)` zeroless in base `b` is `repunit b j`. -/
theorem repunit_family_min_mult (b j a : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (ha1 : 1 ≤ a) (hab : a < b) :
    IsMinZerolessMult b (a * b ^ j + 1) (repunit b j) := by
  have hrpos : 0 < repunit b j := repunit_pos b j hj
  have hrlt : repunit b j < b ^ j := repunit_lt_pow b j hb
  refine ⟨hrpos, ?_, ?_⟩
  · have hmul : repunit b j * (a * b ^ j + 1) = repunit b j + b ^ j * (a * repunit b j) := by ring
    rw [hmul]
    have hdig := digits_block_concat hb hrlt (Nat.mul_pos ha1 hrpos)
    have h1 : Nat.digits b (repunit b j) = List.replicate j 1 := by
      simpa using digits_mul_repunit hb hj le_rfl (by omega : 1 < b)
    have hpad : paddedDigits b j (repunit b j) = List.replicate j 1 := by
      simp [paddedDigits, h1]
    have h2 : Nat.digits b (a * repunit b j) = List.replicate j a :=
      digits_mul_repunit hb hj ha1 hab
    refine ⟨by positivity, ?_⟩
    rw [hdig, hpad, h2, List.mem_append]
    rintro (h | h)
    · rw [List.mem_replicate] at h; omega
    · rw [List.mem_replicate] at h; omega
  · intro k' hk' hz'
    by_contra hlt
    push Not at hlt
    have hk'lt : k' < b ^ j := lt_trans hlt hrlt
    have hmul : k' * (a * b ^ j + 1) = k' + b ^ j * (k' * a) := by ring
    rw [hmul] at hz'
    have hdig := digits_block_concat hb hk'lt (Nat.mul_pos hk' ha1)
    have h0not : 0 ∉ paddedDigits b j k' := by
      intro h0
      exact hz'.2 (by rw [hdig, List.mem_append]; exact Or.inl h0)
    have hallpos : ∀ d ∈ paddedDigits b j k', 1 ≤ d := by
      intro d hd
      by_contra hd0
      have : d = 0 := by omega
      subst this
      exact h0not hd
    have hge := ofDigits_ge_repunit_of_all_pos (b := b) hallpos
    rw [paddedDigits_length hb hk'lt, ofDigits_paddedDigits] at hge
    omega

/-! ### Window sum helpers for Theorem 2 -/

private theorem ofDigits_eq_sum_getD (b : ℕ) (l : List ℕ) :
    Nat.ofDigits b l = ∑ j ∈ Finset.range l.length, l.getD j 0 * b ^ j := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, pow_zero, mul_one, pow_succ', ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem sum_drop_take_eq_sum_Ico (l : List ℕ) (s g : ℕ) (hsg : s + g ≤ l.length) :
    ((l.drop s).take g).sum = ∑ j ∈ Finset.Ico s (s + g), l.getD j 0 := by
  induction g generalizing s with
  | zero => simp
  | succ g ih =>
    have hlen : (l.drop s).length = l.length - s := List.length_drop
    have hne : s < l.length := by omega
    have hdrop : l.drop s = l.getD s 0 :: l.drop (s + 1) := by
      have h1 : l.getD s 0 = l[s] := by simp [List.getD_eq_getElem?_getD, hne]
      rw [h1, List.drop_eq_getElem_cons hne]
    rw [hdrop, List.take_succ_cons, List.sum_cons, ih (s + 1) (by omega)]
    have hico : Finset.Ico s (s + (g + 1)) = insert s (Finset.Ico (s + 1) (s + 1 + g)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.sum_insert (by simp)]

private theorem digits_length_ge_two_of_gt {b n : ℕ} (hb : 2 ≤ b) (hn : b < n) :
    2 ≤ (Nat.digits b n).length := by
  have hlt := lt_pow_digits_length (b := b) (m := n) hb
  by_contra h
  have hle : (Nat.digits b n).length ≤ 1 := by omega
  have hpow : b ^ (Nat.digits b n).length ≤ b ^ 1 := Nat.pow_le_pow_right (by omega) hle
  simp at hpow
  omega

private theorem digits_head_pos_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hndvd : ¬ b ∣ n) :
    1 ≤ (Nat.digits b n).getD 0 0 := by
  have hdig := Nat.digits_eq_cons_digits_div (b := b) (n := n) (by omega) (by omega : n ≠ 0)
  rw [hdig]
  simp only [List.getD_cons_zero]
  have : n % b ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem digits_last_pos {b n : ℕ} (hn : 0 < n) :
    1 ≤ (Nat.digits b n).getD ((Nat.digits b n).length - 1) 0 := by
  have hne : Nat.digits b n ≠ [] := by
    intro h
    have := Nat.ofDigits_digits b n
    rw [h] at this
    simp [Nat.ofDigits] at this
    omega
  have hlast := Nat.getLast_digit_ne_zero b (by omega : n ≠ 0)
  have hlen : 0 < (Nat.digits b n).length := List.length_pos_iff.mpr hne
  have heq : (Nat.digits b n).getD ((Nat.digits b n).length - 1) 0 =
      (Nat.digits b n).getLast hne := by
    rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [heq]
  omega

/-- **Theorem 2 (Window theorem):** For `b ≥ 2`, `n > b` with `¬ b ∣ n`, and
`WindowAdmissible b g (Nat.digits b n)`, `R_g * n` is zeroless in base `b` and `C(b)` holds at
`n` (both the bound and the equality classification). -/
theorem window_theorem (b n g : ℕ) (hb : 2 ≤ b) (hn : b < n) (hndvd : ¬ b ∣ n)
    (hw : WindowAdmissible b g (Nat.digits b n)) :
    Zeroless b (repunit b g * n) ∧ HoldsC b n := by
  set ds := Nat.digits b n
  set L := ds.length
  obtain ⟨hg1, hgL, hwin⟩ := hw
  have hL2 : 2 ≤ L := digits_length_ge_two_of_gt hb hn
  have hd0 : 1 ≤ ds.getD 0 0 := digits_head_pos_of_not_dvd hb (by omega) hndvd
  have hdlast : 1 ≤ ds.getD (L - 1) 0 := digits_last_pos (by omega)
  let W : ℕ → ℕ := fun p => ∑ j ∈ Finset.range L, if j ≤ p ∧ p < j + g then ds.getD j 0 else 0
  have hW_sum : ∑ p ∈ Finset.range (L + g - 1), W p * b ^ p = repunit b g * n := by
    have h1 : ∑ p ∈ Finset.range (L + g - 1), W p * b ^ p =
        ∑ p ∈ Finset.range (L + g - 1),
          ∑ j ∈ Finset.range L, (if j ≤ p ∧ p < j + g then ds.getD j 0 * b ^ p else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [W, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j ∈ Finset.range L,
        ∑ p ∈ Finset.range (L + g - 1), (if j ≤ p ∧ p < j + g then ds.getD j 0 * b ^ p else 0) =
        ∑ j ∈ Finset.range L, repunit b g * (ds.getD j 0 * b ^ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (L + g - 1)).filter (fun p => j ≤ p ∧ p < j + g) =
          (Finset.range g).image (fun i => j + i) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨_, hjp, hpjg⟩
          exact ⟨p - j, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨by omega, by omega, by omega⟩
      rw [hfilt, Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
      simp only [pow_add, repunit, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h2, ← Finset.mul_sum, ← ofDigits_eq_sum_getD, Nat.ofDigits_digits]
  have hW_bounds : ∀ p < L + g - 1, 1 ≤ W p ∧ W p < b := by
    intro p hp
    constructor
    · by_cases hpg : p < g
      · have h0in : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun j => if j ≤ p ∧ p < j + g then ds.getD j 0 else 0)
          (fun _ _ => Nat.zero_le _) h0in
        have hcond : (0 : ℕ) ≤ p ∧ p < 0 + g := ⟨Nat.zero_le _, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hle
        exact le_trans hd0 hle
      · by_cases hpL : L - 1 ≤ p
        · have hlin : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun j => if j ≤ p ∧ p < j + g then ds.getD j 0 else 0)
            (fun _ _ => Nat.zero_le _) hlin
          have hcond : L - 1 ≤ p ∧ p < (L - 1) + g := ⟨hpL, by omega⟩
          simp only [hcond, and_self, ↓reduceIte] at hle
          exact le_trans hdlast hle
        · set s := p + 1 - g
          have hs_eq : W p = ∑ j ∈ Finset.Ico s (s + g), ds.getD j 0 := by
            simp only [W, ← Finset.sum_filter]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hs_eq, ← sum_drop_take_eq_sum_Ico ds s g (by omega)]
          exact (hwin s (by omega)).1
    · have hex_s : ∃ s, s + g ≤ L ∧
          (Finset.range L).filter (fun j => j ≤ p ∧ p < j + g) ⊆ Finset.Ico s (s + g) := by
        by_cases h1 : p + 1 < g
        · refine ⟨0, by omega, ?_⟩
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          simp only [Finset.mem_Ico]; omega
        · by_cases h2 : p < L
          · refine ⟨p + 1 - g, by omega, ?_⟩
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            simp only [Finset.mem_Ico]; omega
          · refine ⟨L - g, by omega, ?_⟩
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            simp only [Finset.mem_Ico]; omega
      obtain ⟨s, hsg, hsub⟩ := hex_s
      have hW_le : W p ≤ ∑ j ∈ Finset.Ico s (s + g), ds.getD j 0 := by
        simp only [W, ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset hsub
      rw [← sum_drop_take_eq_sum_Ico ds s g hsg] at hW_le
      have hle_b := (hwin s hsg).2
      omega
  -- Convert W into list of digits
  let wl : List ℕ := List.ofFn (fun p : Fin (L + g - 1) => W p.1)
  have hwl_len : wl.length = L + g - 1 := List.length_ofFn
  have hwl_val : Nat.ofDigits b wl = repunit b g * n := by
    rw [ofDigits_eq_sum_getD, hwl_len, ← hW_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_range] at hp
    have hget : wl.getD p 0 = W p := by
      simp [wl, List.getD_eq_getElem?_getD, hp]
    rw [hget]
  have hwl_ne : wl ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hwl_len] at this
    simp at this
    omega
  have hwl_bounds : ∀ d ∈ wl, 1 ≤ d ∧ d < b := by
    intro d hd
    simp only [wl, List.mem_ofFn] at hd
    obtain ⟨p, rfl⟩ := hd
    exact hW_bounds p.1 p.2
  have hz_prod : Zeroless b (repunit b g * n) := by
    rw [← hwl_val]
    exact (zeroless_of_ofDigits hb hwl_ne hwl_bounds).1
  refine ⟨hz_prod, ?_⟩
  -- Deduce HoldsC b n
  obtain ⟨k, hk⟩ := exists_min_of_exists_zeroless ⟨repunit b g, repunit_pos b g hg1, hz_prod⟩
  have hk_le : k ≤ repunit b g := hk.2.2 (repunit b g) (repunit_pos b g hg1) hz_prod
  have hcap_k : (b - 1) * k + 2 ≤ b ^ g + 1 := by
    have hmul : (b - 1) * k ≤ (b - 1) * repunit b g := Nat.mul_le_mul_left (b - 1) hk_le
    have hrep := mul_sub_one_repunit b g (by omega)
    omega
  have hpow_le : b ^ g + 1 ≤ b ^ (L - 1) + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
  have hn_ge : b ^ (L - 1) + 1 ≤ n := by
    have hof : n = ∑ j ∈ Finset.range L, ds.getD j 0 * b ^ j := by
      rw [← ofDigits_eq_sum_getD, Nat.ofDigits_digits]
    rw [hof]
    have hsub : ({0, L - 1} : Finset ℕ) ⊆ Finset.range L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun j => ds.getD j 0 * b ^ j) hsub
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ L - 1)] at hsum_le
    simp only [pow_zero, mul_one] at hsum_le
    have hterm : b ^ (L - 1) ≤ ds.getD (L - 1) 0 * b ^ (L - 1) :=
      Nat.le_mul_of_pos_left _ hdlast
    omega
  refine ⟨k, hk, by omega, ?_⟩
  constructor
  · intro heq
    exact ⟨L - 1, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hrep_min := repunit_family_min_mult b j 1 hb hj le_rfl (by omega)
    simp only [one_mul] at hrep_min
    have hkeq : k = repunit b j := isMinZerolessMult_unique hk hrep_min
    rw [hkeq]
    have := mul_sub_one_repunit b j (by omega)
    omega

/-- **Corollary 1:** For `b ≥ 2`, every base-`b` zeroless `n > b` satisfies `C(b)`. -/
theorem holdsC_of_zeroless (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hz : Zeroless b n) :
    HoldsC b n := by
  have hndvd : ¬ b ∣ n := zeroless_imp_not_dvd hb hz
  have hL2 : 2 ≤ (Nat.digits b n).length := digits_length_ge_two_of_gt hb hn
  refine (window_theorem b n 1 hb hn hndvd ?_).2
  refine ⟨le_rfl, by omega, ?_⟩
  intro i hi
  have h1 : (((Nat.digits b n).drop i).take 1).sum = (Nat.digits b n).getD i 0 := by
    rw [sum_drop_take_eq_sum_Ico _ i 1 hi]
    simp
  rw [h1]
  have hi_lt : i < (Nat.digits b n).length := by omega
  have hmem : (Nat.digits b n).getD i 0 ∈ Nat.digits b n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    exact List.getElem_mem hi_lt
  have hlt : (Nat.digits b n).getD i 0 < b := Nat.digits_lt_base (by omega) hmem
  have hne0 : (Nat.digits b n).getD i 0 ≠ 0 := fun h => hz.2 (h ▸ hmem)
  omega

/-- **Corollary 2:** For `b ≥ 2`, every `b < n < b^3` not divisible by `b` satisfies `C(b)`. -/
theorem holdsC_lt_cube (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hcube : n < b ^ 3) (hndvd : ¬ b ∣ n) :
    HoldsC b n := by
  set ds := Nat.digits b n
  have hL2 : 2 ≤ ds.length := digits_length_ge_two_of_gt hb hn
  have hL3 : ds.length ≤ 3 := digits_length_le_of_lt_pow hb hcube
  have hd0 : 1 ≤ ds.getD 0 0 := digits_head_pos_of_not_dvd hb (by omega) hndvd
  have hdlast : 1 ≤ ds.getD (ds.length - 1) 0 := digits_last_pos (by omega)
  have hlt_all : ∀ i < ds.length, ds.getD i 0 < b := by
    intro i hi
    have hmem : ds.getD i 0 ∈ ds := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    exact Nat.digits_lt_base (by omega) hmem
  by_cases h0mem : 0 ∉ ds
  · exact holdsC_of_zeroless b n hb hn ⟨by omega, h0mem⟩
  · push Not at h0mem
    -- Since ds[0] ≥ 1 and ds[L-1] ≥ 1, L must be 3 and ds[1] = 0
    have hL_eq3 : ds.length = 3 := by
      by_contra hne3
      have hL_eq2 : ds.length = 2 := by omega
      rw [List.mem_iff_getElem] at h0mem
      obtain ⟨i, hi, hdi⟩ := h0mem
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · have : ds.getD 0 0 = ds[0] := by simp [List.getD_eq_getElem?_getD, hi]
        omega
      · have : ds.getD (ds.length - 1) 0 = ds[1] := by
          simp [List.getD_eq_getElem?_getD, hL_eq2]
        omega
    have hd1 : ds.getD 1 0 = 0 := by
      rw [List.mem_iff_getElem] at h0mem
      obtain ⟨i, hi, hdi⟩ := h0mem
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi012 with rfl | rfl | rfl
      · have : ds.getD 0 0 = ds[0] := by simp [List.getD_eq_getElem?_getD, hi]
        omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hdi
      · have : ds.getD (ds.length - 1) 0 = ds[2] := by
          simp [List.getD_eq_getElem?_getD, hL_eq3]
        omega
    refine (window_theorem b n 2 hb hn hndvd ?_).2
    have hL_eq3' : (Nat.digits b n).length = 3 := hL_eq3
    refine ⟨by omega, by omega, ?_⟩
    intro i hi
    have hi' : i + 2 ≤ ds.length := hi
    rw [sum_drop_take_eq_sum_Ico ds i 2 hi']
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · have hico : Finset.Ico 0 (0 + 2) = {0, 1} := by decide
      rw [hico, Finset.sum_pair (by decide), hd1, add_zero]
      have := hlt_all 0 (by omega)
      omega
    · have hico : Finset.Ico 1 (1 + 2) = {1, 2} := by decide
      rw [hico, Finset.sum_pair (by decide), hd1, zero_add]
      have h2 : ds.getD 2 0 = ds.getD (ds.length - 1) 0 := by rw [hL_eq3]
      have := hlt_all 2 (by omega)
      omega

/-- **Corollary 3:** For `b ≥ 2`, every two-nonzero-digit integer `A * b^j + C`
(`j ≥ 1`, `1 ≤ A, C < b`) satisfies `C(b)`. -/
theorem holdsC_two_nonzero_digits (b j A C : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j)
    (hA1 : 1 ≤ A) (hAb : A < b) (hC1 : 1 ≤ C) (hCb : C < b) : HoldsC b (A * b ^ j + C) := by
  set n := A * b ^ j + C
  have hn_gt : b < n := by
    have hpow : b ≤ b ^ j := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hj)
    have hA : b ^ j ≤ A * b ^ j := Nat.le_mul_of_pos_left _ hA1
    omega
  have hndvd : ¬ b ∣ n := by
    intro hdvd
    have hpow_dvd : b ∣ A * b ^ j := dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) A
    have hCdvd : b ∣ C := (Nat.dvd_add_right hpow_dvd).mp hdvd
    have := Nat.le_of_dvd (by omega) hCdvd
    omega
  let l : List ℕ := C :: (List.replicate (j - 1) 0 ++ [A])
  have hllen : l.length = j + 1 := by simp [l]; omega
  have hlval : Nat.ofDigits b l = n := by
    simp only [l, Nat.ofDigits, Nat.cast_id, ofDigits_append, ofDigits_replicate, zero_mul,
      List.length_replicate, zero_add, mul_zero, add_zero]
    have : b * (b ^ (j - 1) * A) = A * b ^ j := by
      have hj1 : j - 1 + 1 = j := by omega
      calc b * (b ^ (j - 1) * A) = A * (b ^ (j - 1) * b) := by ring
      _ = A * b ^ (j - 1 + 1) := by rw [pow_succ]
      _ = A * b ^ j := by rw [hj1]
    omega
  have hdig : Nat.digits b n = l := by
    rw [← hlval]
    apply Nat.digits_ofDigits b (by omega)
    · intro d hd
      simp only [l, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
        or_false] at hd
      rcases hd with rfl | ⟨_, rfl⟩ | rfl <;> omega
    · intro hne
      have hlast : l.getLast hne = A := by
        simp [l]
      rw [hlast]
      omega
  refine (window_theorem b n j hb hn_gt hndvd ?_).2
  rw [hdig]
  refine ⟨hj, by omega, ?_⟩
  intro i hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · have hsum : (l.take j).sum = C := by
      simp only [l]
      cases j with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, List.take_succ_cons, List.sum_cons]
        have htake : (List.replicate m 0 ++ [A]).take m = List.replicate m 0 := by
          rw [List.take_append_of_le_length (by simp), List.take_replicate]
          simp
        rw [htake, List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
    simpa [hsum] using And.intro hC1 (by omega : C ≤ b - 1)
  · have hsum : ((l.drop 1).take j).sum = A := by
      simp only [l, List.drop_succ_cons, List.drop_zero]
      have hlen2 : (List.replicate (j - 1) 0 ++ [A]).length = j := by simp; omega
      rw [List.take_of_length_le (by omega), List.sum_append, List.sum_replicate,
        smul_eq_mul, mul_zero, zero_add, List.sum_singleton]
    rw [hsum]
    exact ⟨hA1, by omega⟩

/-- **Corollary 4:** For `b ≥ 2`, every `n > b` not divisible by `b` with base-`b` digit sum
`≤ b - 1` satisfies `C(b)`. -/
theorem holdsC_digit_sum_le (b n : ℕ) (hb : 2 ≤ b) (hn : b < n) (hndvd : ¬ b ∣ n)
    (hsum : (Nat.digits b n).sum ≤ b - 1) : HoldsC b n := by
  set ds := Nat.digits b n
  set L := ds.length
  have hLdef : L = (Nat.digits b n).length := rfl
  have hL2 : 2 ≤ L := digits_length_ge_two_of_gt hb hn
  have hd0 : 1 ≤ ds.getD 0 0 := digits_head_pos_of_not_dvd hb (by omega) hndvd
  have hdlast : 1 ≤ ds.getD (L - 1) 0 := digits_last_pos (by omega)
  refine (window_theorem b n (L - 1) hb hn hndvd ?_).2
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  have hi' : i + (L - 1) ≤ L := by omega
  rw [sum_drop_take_eq_sum_Ico ds i (L - 1) hi']
  constructor
  · have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · have hmem : (0 : ℕ) ∈ Finset.Ico 0 (0 + (L - 1)) := by simp; omega
      exact le_trans hd0 (Finset.single_le_sum (f := fun j => ds.getD j 0) (fun _ _ => Nat.zero_le _) hmem)
    · have hmem : L - 1 ∈ Finset.Ico 1 (1 + (L - 1)) := by simp; omega
      exact le_trans hdlast (Finset.single_le_sum (f := fun j => ds.getD j 0) (fun _ _ => Nat.zero_le _) hmem)
  · have hsub : Finset.Ico i (i + (L - 1)) ⊆ Finset.range L := by
      intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun j => ds.getD j 0) hsub
    have hfull : ∑ j ∈ Finset.range L, ds.getD j 0 = ds.sum := by
      have h1 := sum_drop_take_eq_sum_Ico ds 0 L (by omega)
      simp only [List.drop_zero, zero_add, Nat.Ico_zero_eq_range] at h1
      rw [← h1, List.take_length]
    omega

end ZerolessMultipleExtremalBounds
