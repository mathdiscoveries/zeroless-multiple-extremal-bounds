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
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic

/-!
# Core Definitions and Base-`b` Digit Helpers (`ZerolessMultipleExtremalBounds.Defs`)

Defines the exact predicates exposed by `Challenge.lean` together with shared
base-`b` repunit, padded-digit, and block-concatenation lemmas.
-/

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

/-! ### Repunit identities -/

theorem repunit_zero (b : ℕ) : repunit b 0 = 0 := by
  simp [repunit]

theorem repunit_succ (b j : ℕ) : repunit b (j + 1) = repunit b j + b ^ j := by
  simp [repunit, Finset.sum_range_succ]

theorem repunit_succ' (b j : ℕ) : repunit b (j + 1) = 1 + b * repunit b j := by
  induction j with
  | zero => simp [repunit]
  | succ j ih =>
    calc repunit b (j + 2)
        = repunit b (j + 1) + b ^ (j + 1) := repunit_succ b (j + 1)
      _ = (1 + b * repunit b j) + b * b ^ j := by rw [ih, pow_succ']
      _ = 1 + b * (repunit b j + b ^ j) := by ring
      _ = 1 + b * repunit b (j + 1) := by rw [← repunit_succ]

theorem repunit_pos (b j : ℕ) (hj : 1 ≤ j) : 0 < repunit b j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [repunit_succ']
    omega

theorem mul_sub_one_repunit (b j : ℕ) (hb : 1 ≤ b) :
    (b - 1) * repunit b j + 1 = b ^ j := by
  induction j with
  | zero => simp [repunit]
  | succ j ih =>
    rw [repunit_succ, mul_add, add_right_comm, ih]
    have hmul : b ^ j + (b - 1) * b ^ j = b * b ^ j := by
      calc b ^ j + (b - 1) * b ^ j = (1 + (b - 1)) * b ^ j := by ring
        _ = b * b ^ j := by rw [show 1 + (b - 1) = b by omega]
    rw [hmul, pow_succ']

theorem repunit_lt_pow (b j : ℕ) (hb : 2 ≤ b) : repunit b j < b ^ j := by
  have h := mul_sub_one_repunit b j (by omega)
  have hle : repunit b j ≤ (b - 1) * repunit b j :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem repunit_mono (b : ℕ) {i j : ℕ} (hij : i ≤ j) : repunit b i ≤ repunit b j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hij)

/-! ### Base-`b` digits and block concatenation -/

theorem ofDigits_append (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    simp only [List.cons_append, Nat.ofDigits, Nat.cast_id, List.length_cons, ih, pow_succ']
    ring

theorem ofDigits_replicate (b j d : ℕ) :
    Nat.ofDigits b (List.replicate j d) = d * repunit b j := by
  induction j with
  | zero => simp [repunit]
  | succ j ih =>
    simp only [List.replicate_succ, Nat.ofDigits, Nat.cast_id, ih, repunit_succ']
    ring

theorem ofDigits_pos_of_all_pos (b : ℕ) (l : List ℕ) (hne : l ≠ [])
    (hpos : ∀ d ∈ l, 1 ≤ d) : 0 < Nat.ofDigits b l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [Nat.ofDigits, Nat.cast_id]
    have ha : 1 ≤ a := hpos a (by simp)
    omega

theorem ofDigits_lt_pow_length (b : ℕ) (l : List ℕ) (hlt : ∀ d ∈ l, d < b) :
    Nat.ofDigits b l < b ^ l.length := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a t ih =>
    simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ']
    have ha : a < b := hlt a (by simp)
    have ht : Nat.ofDigits b t < b ^ t.length := ih (fun d hd => hlt d (by simp [hd]))
    have hmul : b * Nat.ofDigits b t + b ≤ b * b ^ t.length := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left b ht
    omega

theorem lt_pow_digits_length {b m : ℕ} (hb : 2 ≤ b) :
    m < b ^ (Nat.digits b m).length := by
  have h := ofDigits_lt_pow_length b (Nat.digits b m) (fun d hd => Nat.digits_lt_base (by omega) hd)
  rwa [Nat.ofDigits_digits] at h

theorem zeroless_of_ofDigits {b : ℕ} (hb : 2 ≤ b) {l : List ℕ} (hne : l ≠ [])
    (hbounds : ∀ d ∈ l, 1 ≤ d ∧ d < b) :
    Zeroless b (Nat.ofDigits b l) ∧ Nat.digits b (Nat.ofDigits b l) = l := by
  have hlt : ∀ d ∈ l, d < b := fun d hd => (hbounds d hd).2
  have hlast : ∀ h : l ≠ [], l.getLast h ≠ 0 := by
    intro h
    have hmem : l.getLast h ∈ l := List.getLast_mem h
    have hge := (hbounds _ hmem).1
    omega
  have hdig : Nat.digits b (Nat.ofDigits b l) = l :=
    Nat.digits_ofDigits b (by omega) l hlt hlast
  refine ⟨⟨ofDigits_pos_of_all_pos b l hne (fun d hd => (hbounds d hd).1), ?_⟩, hdig⟩
  rw [hdig]
  intro h0
  have := (hbounds 0 h0).1
  omega

theorem digits_mul_repunit {b j a : ℕ} (hb : 2 ≤ b) (hj : 1 ≤ j) (ha1 : 1 ≤ a) (hab : a < b) :
    Nat.digits b (a * repunit b j) = List.replicate j a := by
  rw [← ofDigits_replicate]
  refine (zeroless_of_ofDigits hb ?_ ?_).2
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro d hd
    rw [List.mem_replicate] at hd
    rw [hd.2]
    exact ⟨ha1, hab⟩

/-- Pad `Nat.digits b x` on the right with zeros to length `j` (for `x < b ^ j`). -/
def paddedDigits (b j x : ℕ) : List ℕ :=
  Nat.digits b x ++ List.replicate (j - (Nat.digits b x).length) 0

theorem digits_length_le_of_lt_pow {b j x : ℕ} (hb : 2 ≤ b) (hx : x < b ^ j) :
    (Nat.digits b x).length ≤ j := by
  induction j generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp
  | succ j ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Nat.digits_eq_cons_digits_div (b := b) (n := x) (by omega) hx0, List.length_cons]
      have hdiv : x / b < b ^ j := by
        rw [pow_succ'] at hx
        exact Nat.div_lt_of_lt_mul hx
      have := ih hdiv
      omega

theorem paddedDigits_length {b j x : ℕ} (hb : 2 ≤ b) (hx : x < b ^ j) :
    (paddedDigits b j x).length = j := by
  have hlen := digits_length_le_of_lt_pow hb hx
  simp only [paddedDigits, List.length_append, List.length_replicate]
  omega

theorem paddedDigits_lt {b j x : ℕ} (hb : 2 ≤ b) :
    ∀ d ∈ paddedDigits b j x, d < b := by
  intro d hd
  simp only [paddedDigits, List.mem_append, List.mem_replicate] at hd
  rcases hd with hd | ⟨_, rfl⟩
  · exact Nat.digits_lt_base (by omega) hd
  · omega

theorem ofDigits_paddedDigits {b j x : ℕ} :
    Nat.ofDigits b (paddedDigits b j x) = x := by
  unfold paddedDigits
  rw [ofDigits_append, Nat.ofDigits_digits, ofDigits_replicate, zero_mul, mul_zero, add_zero]

theorem digits_getElem_eq_div_mod {b : ℕ} (hb : 2 ≤ b) :
    ∀ (i x : ℕ) (hi : i < (Nat.digits b x).length),
      (Nat.digits b x)[i]'hi = (x / b ^ i) % b
  | 0, x, hi => by
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp at hi
    have hdig := Nat.digits_eq_cons_digits_div (b := b) (n := x) (by omega) hx0
    simp only [hdig, List.getElem_cons_zero, pow_zero, Nat.div_one]
  | i + 1, x, hi => by
    have hx0 : x ≠ 0 := by
      intro h; subst h; simp at hi
    have hdig := Nat.digits_eq_cons_digits_div (b := b) (n := x) (by omega) hx0
    have hi' : i < (Nat.digits b (x / b)).length := by
      rw [hdig, List.length_cons] at hi; omega
    have hstep : (Nat.digits b x)[i + 1]'hi = (Nat.digits b (x / b))[i]'hi' := by
      simp only [hdig, List.getElem_cons_succ]
    rw [hstep, digits_getElem_eq_div_mod hb i (x / b) hi', Nat.div_div_eq_div_mul, pow_succ']

theorem paddedDigits_getElem_eq_div_mod {b j x i : ℕ} (hb : 2 ≤ b) (hx : x < b ^ j)
    (hi : i < j) :
    (paddedDigits b j x)[i]'(by rw [paddedDigits_length hb hx]; exact hi) =
      (x / b ^ i) % b := by
  simp only [paddedDigits]
  by_cases hil : i < (Nat.digits b x).length
  · rw [List.getElem_append_left hil]
    exact digits_getElem_eq_div_mod hb i x hil
  · rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_replicate]
    have hlt : x < b ^ i :=
      lt_of_lt_of_le (lt_pow_digits_length hb) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem digits_block_concat {b j x q : ℕ} (hb : 2 ≤ b) (hx : x < b ^ j) (hq : 0 < q) :
    Nat.digits b (x + b ^ j * q) = paddedDigits b j x ++ Nat.digits b q := by
  have hval : Nat.ofDigits b (paddedDigits b j x ++ Nat.digits b q) = x + b ^ j * q := by
    rw [ofDigits_append, ofDigits_paddedDigits, paddedDigits_length hb hx, Nat.ofDigits_digits]
  rw [← hval]
  apply Nat.digits_ofDigits b (by omega)
  · intro d hd
    rw [List.mem_append] at hd
    rcases hd with hd | hd
    · exact paddedDigits_lt hb d hd
    · exact Nat.digits_lt_base (by omega) hd
  · intro _
    have hqne : Nat.digits b q ≠ [] := by
      intro h
      have := Nat.ofDigits_digits b q
      rw [h] at this
      simp [Nat.ofDigits] at this
      omega
    rw [List.getLast_append_of_ne_nil _ hqne]
    exact Nat.getLast_digit_ne_zero b (by omega)

theorem ofDigits_ge_repunit_of_all_pos {b : ℕ} {l : List ℕ}
    (hpos : ∀ d ∈ l, 1 ≤ d) : repunit b l.length ≤ Nat.ofDigits b l := by
  induction l with
  | nil => simp [repunit, Nat.ofDigits]
  | cons a t ih =>
    simp only [List.length_cons, repunit_succ', Nat.ofDigits, Nat.cast_id]
    have ha : 1 ≤ a := hpos a (by simp)
    have ht : repunit b t.length ≤ Nat.ofDigits b t :=
      ih (fun d hd => hpos d (by simp [hd]))
    have hmul : b * repunit b t.length ≤ b * Nat.ofDigits b t :=
      Nat.mul_le_mul_left b ht
    omega

theorem zeroless_imp_not_dvd {b m : ℕ} (hb : 2 ≤ b) (hz : Zeroless b m) : ¬ b ∣ m := by
  intro hdvd
  have hm0 : m ≠ 0 := by have := hz.1; omega
  have hdig := Nat.digits_eq_cons_digits_div (b := b) (n := m) (by omega) hm0
  have h0 : m % b = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [h0] at hdig
  have hmem : 0 ∈ Nat.digits b m := by rw [hdig]; simp
  exact hz.2 hmem

theorem isMinZerolessMult_unique {b n k₁ k₂ : ℕ}
    (h₁ : IsMinZerolessMult b n k₁) (h₂ : IsMinZerolessMult b n k₂) : k₁ = k₂ :=
  le_antisymm (h₁.2.2 k₂ h₂.1 h₂.2.1) (h₂.2.2 k₁ h₁.1 h₁.2.1)

theorem exists_min_of_exists_zeroless {b n : ℕ}
    (hex : ∃ k, 0 < k ∧ Zeroless b (k * n)) :
    ∃ k, IsMinZerolessMult b n k := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro k' hk' hz'
  exact Nat.find_min' hex ⟨hk', hz'⟩

theorem holdsC_of_strict_witness {b n k : ℕ} (hk : 0 < k)
    (hz : Zeroless b (k * n)) (hstrict : (b - 1) * k + 2 < n)
    (hneq : ∀ j, 1 ≤ j → n ≠ b ^ j + 1) : HoldsC b n := by
  obtain ⟨k₀, hk₀⟩ := exists_min_of_exists_zeroless ⟨k, hk, hz⟩
  have hle : k₀ ≤ k := hk₀.2.2 k hk hz
  have hmul : (b - 1) * k₀ ≤ (b - 1) * k := Nat.mul_le_mul_left (b - 1) hle
  refine ⟨k₀, hk₀, by omega, ?_⟩
  constructor
  · intro heq; omega
  · rintro ⟨j, hj, rfl⟩; exact absurd rfl (hneq j hj)

end ZerolessMultipleExtremalBounds
