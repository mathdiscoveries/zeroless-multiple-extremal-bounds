/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Section 5 Observation: Cantor-Set Displacement on the Divisor Family

Proves `divisor_family_cantor_gap`: if `d ≥ 2`, `d * n = b^j + 1`, `k = d * m + r` with
`m ≥ 1`, `1 ≤ r < d`, `(b - 1) * k + 2 ≤ n`, and `k * n` is zeroless in base `b`, then the
base-`b` zeroless Cantor set `K` contains a real `x` whose positive displacement `x - r / d`
equals `(k / d + 1 / (b - 1)) / b^j` and is at most `(1 + (d - 1)^2 / b^j) / ((b - 1) * d^2)`.
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

private theorem sum_padded_digits_real {b j x : ℕ} (hb : 2 ≤ b) (hx : x < b ^ j) :
    ∑ i ∈ Finset.range j, (((x / b ^ (j - 1 - i)) % b : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) =
      (x : ℝ) / (b : ℝ) ^ j := by
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hbj_ne : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j hb_ne
  rw [eq_div_iff hbj_ne, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range j,
      (((x / b ^ (j - 1 - i)) % b : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) * (b : ℝ) ^ j =
        (((x / b ^ (j - 1 - i)) % b : ℕ) : ℝ) * (b : ℝ) ^ (j - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hexp : (b : ℝ) ^ j = (b : ℝ) ^ (i + 1) * (b : ℝ) ^ (j - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hrev : ∑ i ∈ Finset.range j,
      (((x / b ^ (j - 1 - i)) % b : ℕ) : ℝ) * (b : ℝ) ^ (j - 1 - i) =
      ∑ t ∈ Finset.range j, (((x / b ^ t) % b : ℕ) : ℝ) * (b : ℝ) ^ t :=
    Finset.sum_range_reflect (fun t => (((x / b ^ t) % b : ℕ) : ℝ) * (b : ℝ) ^ t) j
  rw [hrev]
  have hnat : ∑ t ∈ Finset.range j, ((x / b ^ t) % b) * b ^ t = x := by
    have hof := ofDigits_paddedDigits (b := b) (j := j) (x := x)
    have hlen := paddedDigits_length hb hx
    have hsum : Nat.ofDigits b (paddedDigits b j x) =
        ∑ t ∈ Finset.range j, ((x / b ^ t) % b) * b ^ t := by
      have haux : ∀ l : List ℕ,
          Nat.ofDigits b l = ∑ t ∈ Finset.range l.length, l.getD t 0 * b ^ t := by
        intro l
        induction l with
        | nil => simp [Nat.ofDigits]
        | cons a l ih =>
          simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, Finset.sum_range_succ',
            List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ', ih,
            Finset.mul_sum]
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i _; ring
      rw [haux, hlen]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hget : (paddedDigits b j x).getD t 0 = (x / b ^ t) % b := by
        have ht' : t < (paddedDigits b j x).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
        exact paddedDigits_getElem_eq_div_mod hb hx ht
      rw [hget]
    omega
  exact_mod_cast hnat

/-- **Section 5 Observation:** Cantor-set displacement identity and upper bound on the
divisor family `d * n = b^j + 1`. -/
theorem divisor_family_cantor_gap (b j d n m r : ℕ) (hb : 2 ≤ b) (hj : 1 ≤ j) (hd : 2 ≤ d)
    (hdn : d * n = b ^ j + 1) (hm : 1 ≤ m) (hr1 : 1 ≤ r) (hrd : r < d)
    (hcap : (b - 1) * (d * m + r) + 2 ≤ n) (hz : Zeroless b ((d * m + r) * n)) :
    ∃ digit : ℕ → ℕ, ∃ x : ℝ, (∀ i, 1 ≤ digit i ∧ digit i < b) ∧
      HasSum (fun i => (digit i : ℝ) / (b : ℝ) ^ (i + 1)) x ∧ 0 < x - (r : ℝ) / d ∧
      x - (r : ℝ) / d = (((d * m + r : ℕ) : ℝ) / d + 1 / (b - 1 : ℝ)) / (b ^ j : ℝ) ∧
      x - (r : ℝ) / d ≤ (1 + ((d - 1 : ℝ) ^ 2) / (b ^ j : ℝ)) / ((b - 1 : ℝ) * (d : ℝ) ^ 2) := by
  have _ := hj
  have h1_le : d * m + r ≤ (b - 1) * (d * m + r) := Nat.le_mul_of_pos_left _ (by omega)
  have hm_le_dm : m ≤ d * m := Nat.le_mul_of_pos_left _ (by omega)
  have hm_add2_le_n : m + 2 ≤ n := by omega
  have hrn_add_n : r * n + n ≤ b ^ j + 1 := by
    have h1 : (r + 1) * n ≤ d * n := Nat.mul_le_mul_right n (by omega)
    rw [add_mul, one_mul, hdn] at h1
    exact h1
  have hlow_lt : m + r * n < b ^ j := by omega
  have hblock : (d * m + r) * n = (m + r * n) + b ^ j * m := by
    have : (d * m + r) * n = m * (d * n) + r * n := by ring
    rw [this, hdn]
    ring
  rw [hblock] at hz
  have hdig := digits_block_concat hb hlow_lt (by omega : 0 < m)
  have hlow_nz : ∀ t < j, 1 ≤ ((m + r * n) / b ^ t) % b ∧ ((m + r * n) / b ^ t) % b < b := by
    intro t ht
    have hlt_b : ((m + r * n) / b ^ t) % b < b := Nat.mod_lt _ (by omega)
    have hmem : ((m + r * n) / b ^ t) % b ∈ paddedDigits b j (m + r * n) := by
      have ht' : t < (paddedDigits b j (m + r * n)).length := by
        rw [paddedDigits_length hb hlow_lt]; exact ht
      rw [← paddedDigits_getElem_eq_div_mod hb hlow_lt ht]
      exact List.getElem_mem ht'
    have hne0 : ((m + r * n) / b ^ t) % b ≠ 0 := by
      intro h0
      rw [h0] at hmem
      exact hz.2 (by rw [hdig, List.mem_append]; exact Or.inl hmem)
    exact ⟨by omega, hlt_b⟩
  let digit : ℕ → ℕ := fun i => if i < j then ((m + r * n) / b ^ (j - 1 - i)) % b else 1
  let x : ℝ := (((m + r * n : ℕ) : ℝ) + 1 / ((b : ℝ) - 1)) / (b : ℝ) ^ j
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hbj_pos : (0 : ℝ) < (b : ℝ) ^ j := pow_pos hb_pos j
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hb1_ne : (b : ℝ) - 1 ≠ 0 := ne_of_gt hb1_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hbj_ne : (b : ℝ) ^ j ≠ 0 := ne_of_gt hbj_pos
  have hdn_r : (d : ℝ) * (n : ℝ) = (b : ℝ) ^ j + 1 := by exact_mod_cast hdn
  have hdiff : x - (r : ℝ) / (d : ℝ) =
      (((d * m + r : ℕ) : ℝ) / (d : ℝ) + 1 / ((b : ℝ) - 1)) / (b : ℝ) ^ j := by
    dsimp only [x]
    push_cast
    field_simp
    linear_combination (r : ℝ) * ((b : ℝ) - 1) * hdn_r
  refine ⟨digit, x, ?_, ?_, ?_, hdiff, ?_⟩
  · intro i
    dsimp only [digit]
    split_ifs with hi
    · exact hlow_nz (j - 1 - i) (by omega)
    · exact ⟨le_rfl, by omega⟩
  · have hinv_lt : (1 : ℝ) / (b : ℝ) < 1 := by
      rw [div_lt_one hb_pos]
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have htail_base : HasSum (fun t : ℕ => ((1 : ℝ) / (b : ℝ)) ^ t) ((1 - 1 / (b : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by positivity) hinv_lt
    have htail : HasSum (fun t : ℕ => (digit (t + j) : ℝ) / (b : ℝ) ^ (t + j + 1))
        ((1 / ((b : ℝ) - 1)) / (b : ℝ) ^ j) := by
      have hscale : HasSum (fun t : ℕ => (1 / (b : ℝ) ^ (j + 1)) * ((1 : ℝ) / (b : ℝ)) ^ t)
          ((1 / (b : ℝ) ^ (j + 1)) * (1 - 1 / (b : ℝ))⁻¹) := htail_base.mul_left _
      have hfn : (fun t : ℕ => (digit (t + j) : ℝ) / (b : ℝ) ^ (t + j + 1)) =
          (fun t : ℕ => (1 / (b : ℝ) ^ (j + 1)) * ((1 : ℝ) / (b : ℝ)) ^ t) := by
        ext t
        have hnotlt : ¬ (t + j < j) := by omega
        simp only [digit, hnotlt, ↓reduceIte, Nat.cast_one, one_div, inv_pow, ← mul_inv]
        rw [show t + j + 1 = (j + 1) + t by omega, pow_add]
      have hval : (1 / (b : ℝ) ^ (j + 1)) * (1 - 1 / (b : ℝ))⁻¹ =
          (1 / ((b : ℝ) - 1)) / (b : ℝ) ^ j := by
        rw [pow_succ]
        field_simp
      rw [hfn, ← hval]
      exact hscale
    have hhead : ∑ i ∈ Finset.range j, (digit i : ℝ) / (b : ℝ) ^ (i + 1) =
        ((m + r * n : ℕ) : ℝ) / (b : ℝ) ^ j := by
      have heq : ∑ i ∈ Finset.range j, (digit i : ℝ) / (b : ℝ) ^ (i + 1) =
          ∑ i ∈ Finset.range j, (((m + r * n) / b ^ (j - 1 - i) % b : ℕ) : ℝ) / (b : ℝ) ^ (i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [digit, hi]
      rw [heq]
      exact sum_padded_digits_real hb hlow_lt
    have htail_sub : HasSum (fun t : ℕ => (digit (t + j) : ℝ) / (b : ℝ) ^ (t + j + 1))
        (x - ∑ i ∈ Finset.range j, (digit i : ℝ) / (b : ℝ) ^ (i + 1)) := by
      have hsub : (1 / ((b : ℝ) - 1)) / (b : ℝ) ^ j =
          x - ∑ i ∈ Finset.range j, (digit i : ℝ) / (b : ℝ) ^ (i + 1) := by
        rw [hhead]
        dsimp only [x]
        ring
      rwa [← hsub]
    exact (hasSum_nat_add_iff' j (f := fun i => (digit i : ℝ) / (b : ℝ) ^ (i + 1))).mp htail_sub
  · rw [hdiff]
    have hnum_pos : (0 : ℝ) < ((d * m + r : ℕ) : ℝ) / (d : ℝ) + 1 / ((b : ℝ) - 1) := by
      have h1 : (0 : ℝ) ≤ ((d * m + r : ℕ) : ℝ) / (d : ℝ) := by positivity
      have h2 : (0 : ℝ) < 1 / ((b : ℝ) - 1) := one_div_pos.mpr hb1_pos
      linarith
    exact div_pos hnum_pos hbj_pos
  · rw [hdiff]
    have hcap_r : ((b : ℝ) - 1) * ((d : ℝ) * (m : ℝ) + (r : ℝ)) + 2 ≤ (n : ℝ) := by
      have h1 : ((b - 1 : ℕ) : ℝ) * ((d * m + r : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast hcap
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h1
      push_cast at h1
      exact h1
    have h1 : ((b : ℝ) - 1) * (d : ℝ) * ((d : ℝ) * (m : ℝ) + (r : ℝ)) + 2 * (d : ℝ) ≤
        (b : ℝ) ^ j + 1 := by
      have hmul := mul_le_mul_of_nonneg_left hcap_r (le_of_lt hd_pos)
      linarith [hdn_r]
    have h2 : ((b : ℝ) - 1) * (d : ℝ) * ((d : ℝ) * (m : ℝ) + (r : ℝ)) + (d : ℝ) ^ 2 ≤
        (b : ℝ) ^ j + ((d : ℝ) - 1) ^ 2 := by
      linarith
    have hdenom_pos : (0 : ℝ) < ((b : ℝ) - 1) * (d : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hbj_pos hdenom_pos]
    push_cast
    field_simp
    linarith [h2]

end ZerolessMultipleExtremalBounds
