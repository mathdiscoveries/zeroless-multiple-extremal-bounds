/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds.RepunitAndWindow
public import ZerolessMultipleExtremalBounds.Base3Witness

import Mathlib.Tactic

/-!
# Theorem 4: Base-3 Least Failure `n = 2362` and Infinite Failure Family `(3^(6t+9) + 1) / 7`

Proves:
- `base3_least_failure`: `C(3)` holds for all `3 < n < 2362` not divisible by `3`, fails at
  `n = 2362`, and `Z_3(2362) = 1324`.
- `base3_infinite_failures`: for every `t : ℕ`, `7 * n = 3^(6t + 9) + 1` gives an admissible
  `n > 3` with no zeroless multiple below `7 * 3^(6t + 5) * n`, so `C(3)` fails at `n`.
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

/-! ### Pure-kernel base-3 zeroless decision procedure -/

/-- Fuel-bounded pure-kernel base-3 zeroless test (`isZeroless3Aux f m = true ↔ Zeroless 3 m`
for all `m < 3 ^ f`). -/
def isZeroless3Aux : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m =>
    if m = 0 then false
    else if m % 3 = 0 then false
    else if m / 3 = 0 then true
    else isZeroless3Aux f (m / 3)

theorem isZeroless3Aux_iff : ∀ (f m : ℕ), m < 3 ^ f →
    (isZeroless3Aux f m = true ↔ Zeroless 3 m)
  | 0, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [isZeroless3Aux, Zeroless]
  | f + 1, m, hm => by
    simp only [isZeroless3Aux]
    by_cases hm0 : m = 0
    · subst hm0; simp [Zeroless]
    · simp only [hm0, ↓reduceIte]
      have hdig := Nat.digits_eq_cons_digits_div (b := 3) (n := m) (by omega) hm0
      by_cases hmod : m % 3 = 0
      · simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hz
        have h0 : 0 ∈ Nat.digits 3 m := by rw [hdig, hmod]; simp
        exact hz.2 h0
      · simp only [hmod, ↓reduceIte]
        by_cases hdiv : m / 3 = 0
        · simp only [hdiv, ↓reduceIte, true_iff]
          refine ⟨by omega, ?_⟩
          rw [hdig, hdiv, Nat.digits_zero]
          simp [Ne.symm hmod]
        · simp only [hdiv, ↓reduceIte]
          have hdiv_lt : m / 3 < 3 ^ f := by
            rw [pow_succ'] at hm
            omega
          rw [isZeroless3Aux_iff f (m / 3) hdiv_lt]
          constructor
          · intro hz
            refine ⟨by omega, ?_⟩
            rw [hdig, List.mem_cons]
            rintro (h | h)
            · omega
            · exact hz.2 h
          · intro hz
            refine ⟨by omega, ?_⟩
            intro h0
            exact hz.2 (by rw [hdig, List.mem_cons]; exact Or.inr h0)

/-- Verify no `lo ≤ k < lo + len` gives a base-3 zeroless multiple of `n` (recursion depth `len`). -/
def checkNoZeroless3Range (n lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => !isZeroless3Aux 14 (lo * n) && checkNoZeroless3Range n (lo + 1) len

private theorem checkNoZeroless3Range_sound (n : ℕ) :
    ∀ (len lo : ℕ), checkNoZeroless3Range n lo len = true →
      ∀ k, lo ≤ k → k < lo + len → k * n < 3 ^ 14 → ¬ Zeroless 3 (k * n)
  | 0, _, _, _, hlo, hhi, _ => by omega
  | len + 1, lo, hchk, k, hlo, hhi, hlt => by
    simp only [checkNoZeroless3Range, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    by_cases heq : k = lo
    · subst heq
      intro hz
      have := (isZeroless3Aux_iff 14 (k * n) hlt).mpr hz
      rw [hchk.1] at this
      cases this
    · exact checkNoZeroless3Range_sound n len (lo + 1) hchk.2 k (by omega) (by omega) hlt

/-- Verify `numBlocks` consecutive blocks of length `100` starting at `lo` (outer depth `numBlocks`). -/
def checkNoZeroless3Blocks (n lo : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkNoZeroless3Range n lo 100 && checkNoZeroless3Blocks n (lo + 100) b

private theorem checkNoZeroless3Blocks_sound (n : ℕ) :
    ∀ (b lo : ℕ), checkNoZeroless3Blocks n lo b = true →
      ∀ k, lo ≤ k → k < lo + 100 * b → k * n < 3 ^ 14 → ¬ Zeroless 3 (k * n)
  | 0, _, _, _, hlo, hhi, _ => by omega
  | b + 1, lo, hchk, k, hlo, hhi, hlt => by
    simp only [checkNoZeroless3Blocks, Bool.and_eq_true] at hchk
    by_cases h100 : k < lo + 100
    · exact checkNoZeroless3Range_sound n 100 lo hchk.1 k hlo h100 hlt
    · exact checkNoZeroless3Blocks_sound n b (lo + 100) hchk.2 k (by omega) (by omega) hlt

/-- Verify one chunk of `base3WitChunks` sequentially from `start` (depth ≤ 100). -/
def checkWitChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: rest =>
    (if n % 3 == 0 || n == 28 || n == 82 || n == 244 || n == 730 || n == 2188 then true
     else decide (0 < k) && decide (2 * k + 2 < n) && isZeroless3Aux 15 (k * n)) &&
    checkWitChunk (n + 1) rest

private theorem checkWitChunk_sound : ∀ (start : ℕ) (ws : List ℕ),
    checkWitChunk start ws = true →
    ∀ i, i < ws.length →
      (start + i) % 3 ≠ 0 → start + i ≠ 28 → start + i ≠ 82 →
      start + i ≠ 244 → start + i ≠ 730 → start + i ≠ 2188 →
      ∃ k, 0 < k ∧ 2 * k + 2 < start + i ∧ isZeroless3Aux 15 (k * (start + i)) = true
  | _, [], _, i, hi => by simp at hi
  | start, k :: rest, hchk, i, hi => by
    simp only [checkWitChunk, Bool.and_eq_true] at hchk
    cases i with
    | zero =>
      intro hn3 h28 h82 h244 h730 h2188
      simp only [Nat.add_zero] at hn3 h28 h82 h244 h730 h2188 ⊢
      have hcond : (start % 3 == 0 || start == 28 || start == 82 ||
          start == 244 || start == 730 || start == 2188) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        exact ⟨⟨⟨⟨⟨hn3, h28⟩, h82⟩, h244⟩, h730⟩, h2188⟩
      have h1 := hchk.1
      rw [hcond] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨k, h1.1.1, h1.1.2, h1.2⟩
    | succ i' =>
      intro hn3 h28 h82 h244 h730 h2188
      have hi' : i' < rest.length := by simp at hi; omega
      have hshift : start + (i' + 1) = (start + 1) + i' := by omega
      rw [hshift] at hn3 h28 h82 h244 h730 h2188 ⊢
      exact checkWitChunk_sound (start + 1) rest hchk.2 i' hi' hn3 h28 h82 h244 h730 h2188

/-- Verify a list of witness chunks sequentially (outer depth ≤ 24, inner depth ≤ 100). -/
def checkWitChunks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | start, ch :: rest => checkWitChunk start ch && checkWitChunks (start + ch.length) rest

def chunksTotalLen : List (List ℕ) → ℕ
  | [] => 0
  | ch :: rest => ch.length + chunksTotalLen rest

private theorem checkWitChunks_sound : ∀ (start : ℕ) (cs : List (List ℕ)),
    checkWitChunks start cs = true →
    ∀ i, i < chunksTotalLen cs →
      (start + i) % 3 ≠ 0 → start + i ≠ 28 → start + i ≠ 82 →
      start + i ≠ 244 → start + i ≠ 730 → start + i ≠ 2188 →
      ∃ k, 0 < k ∧ 2 * k + 2 < start + i ∧ isZeroless3Aux 15 (k * (start + i)) = true
  | _, [], _, i, hi => by simp [chunksTotalLen] at hi
  | start, ch :: rest, hchk, i, hi => by
    simp only [checkWitChunks, Bool.and_eq_true] at hchk
    simp only [chunksTotalLen] at hi
    by_cases hich : i < ch.length
    · exact checkWitChunk_sound start ch hchk.1 i hich
    · intro hn3 h28 h82 h244 h730 h2188
      have hshift : start + i = (start + ch.length) + (i - ch.length) := by omega
      rw [hshift] at hn3 h28 h82 h244 h730 h2188 ⊢
      exact checkWitChunks_sound (start + ch.length) rest hchk.2 (i - ch.length) (by omega)
        hn3 h28 h82 h244 h730 h2188

private theorem checkNoZeroless3_2362_blocks : checkNoZeroless3Blocks 2362 1 13 = true := by decide

private theorem checkNoZeroless3_2362_tail : checkNoZeroless3Range 2362 1301 23 = true := by decide

private theorem isZeroless3_1324_2362 : isZeroless3Aux 14 (1324 * 2362) = true := by decide

private theorem checkWitChunks_27 : checkWitChunks 27 base3WitChunks = true := by decide

private theorem base3WitChunks_len : chunksTotalLen base3WitChunks = 2335 := by decide

/-- **Theorem 4(a) (Base-3 least failure):** `C(3)` holds for all `3 < n < 2362` not divisible
by `3`, fails at `n = 2362`, and `Z_3(2362) = 1324`. -/
theorem base3_least_failure :
    (∀ n, 3 < n → n < 2362 → ¬ 3 ∣ n → HoldsC 3 n) ∧ ¬ HoldsC 3 2362 ∧ IsMinZerolessMult 3 2362 1324 := by
  have hmin2362 : IsMinZerolessMult 3 2362 1324 := by
    refine ⟨by decide, (isZeroless3Aux_iff 14 (1324 * 2362) (by decide)).mp isZeroless3_1324_2362, ?_⟩
    intro k' hk' hz'
    by_contra hlt
    push Not at hlt
    by_cases h1301 : k' < 1301
    · exact checkNoZeroless3Blocks_sound 2362 13 1 checkNoZeroless3_2362_blocks k' (by omega)
        (by omega) (by omega) hz'
    · exact checkNoZeroless3Range_sound 2362 23 1301 checkNoZeroless3_2362_tail k' (by omega)
        (by omega) (by omega) hz'
  refine ⟨?_, ?_, hmin2362⟩
  · intro n hn3 hn2362 hndvd
    by_cases hn27 : n < 27
    · exact holdsC_lt_cube 3 n (by omega) hn3 hn27 hndvd
    · by_cases h28 : n = 28
      · subst h28
        simpa using holdsC_two_nonzero_digits 3 3 1 1 (by omega) (by omega) le_rfl (by omega)
          le_rfl (by omega)
      · by_cases h82 : n = 82
        · subst h82
          simpa using holdsC_two_nonzero_digits 3 4 1 1 (by omega) (by omega) le_rfl (by omega)
            le_rfl (by omega)
        · by_cases h244 : n = 244
          · subst h244
            simpa using holdsC_two_nonzero_digits 3 5 1 1 (by omega) (by omega) le_rfl (by omega)
              le_rfl (by omega)
          · by_cases h730 : n = 730
            · subst h730
              simpa using holdsC_two_nonzero_digits 3 6 1 1 (by omega) (by omega) le_rfl (by omega)
                le_rfl (by omega)
            · by_cases h2188 : n = 2188
              · subst h2188
                simpa using holdsC_two_nonzero_digits 3 7 1 1 (by omega) (by omega) le_rfl (by omega)
                  le_rfl (by omega)
              · have hmod3 : n % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
                have hi : n - 27 < chunksTotalLen base3WitChunks := by
                  rw [base3WitChunks_len]; omega
                have hsum_eq : 27 + (n - 27) = n := by omega
                obtain ⟨k, hk0, hstrict, hzk⟩ :=
                  checkWitChunks_sound 27 base3WitChunks checkWitChunks_27 (n - 27) hi
                    (by rwa [hsum_eq]) (by rwa [hsum_eq]) (by rwa [hsum_eq])
                    (by rwa [hsum_eq]) (by rwa [hsum_eq]) (by rwa [hsum_eq])
                rw [hsum_eq] at hstrict hzk
                have hkn_lt : k * n < 3 ^ 15 := by
                  have h1 : k ≤ 1180 := by omega
                  have h2 : k * n ≤ 1180 * 2362 := Nat.mul_le_mul h1 (by omega)
                  omega
                have hz : Zeroless 3 (k * n) := (isZeroless3Aux_iff 15 (k * n) hkn_lt).mp hzk
                refine holdsC_of_strict_witness hk0 hz (by omega) ?_
                intro j hj hnj
                have hjlt : j < 8 := by
                  by_contra hj8
                  push Not at hj8
                  have hpow : 3 ^ 8 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) hj8
                  omega
                interval_cases j <;> omega
  · rintro ⟨k, hk, hle, _⟩
    have hkeq : k = 1324 := isMinZerolessMult_unique hk hmin2362
    subst hkeq
    omega

/-! ### Theorem 4(b): Infinite failure family `n = (3^(6t + 9) + 1) / 7` -/

private theorem seven_dvd_three_pow_add_one (t : ℕ) : 7 ∣ 3 ^ (6 * t + 9) + 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep : 3 ^ (6 * (t + 1) + 9) + 1 + 728 = 729 * (3 ^ (6 * t + 9) + 1) := by
      have hexp : 6 * (t + 1) + 9 = (6 * t + 9) + 6 := by omega
      rw [hexp, pow_add]
      ring
    have hdvd_rhs : 7 ∣ 3 ^ (6 * (t + 1) + 9) + 1 + 728 := by
      rw [hstep]; exact dvd_mul_of_dvd_right ih 729
    exact (Nat.dvd_add_left (by decide : 7 ∣ 728)).mp hdvd_rhs

private theorem not_zeroless_of_padded_zero_digit {b d x q i : ℕ} (hb : 2 ≤ b)
    (hx : x < b ^ d) (hq : 0 < q) (hi : i < d) (hzero : (x / b ^ i) % b = 0) :
    ¬ Zeroless b (x + b ^ d * q) := by
  intro hz
  have hdig := digits_block_concat hb hx hq
  have hlen : (paddedDigits b d x).length = d := paddedDigits_length hb hx
  have hmem : (paddedDigits b d x)[i]'(by omega) ∈ Nat.digits b (x + b ^ d * q) := by
    rw [hdig, List.mem_append]
    exact Or.inl (List.getElem_mem (by omega))
  have hval : (paddedDigits b d x)[i]'(by omega) = 0 := by
    rw [paddedDigits_getElem_eq_div_mod hb hx hi]
    exact hzero
  rw [hval] at hmem
  exact hz.2 hmem

private theorem mod_729_unique (a : ℕ) (ha : a < 729) (h : (7 * a) % 729 = 1) : a = 625 := by
  have h1 : (104 * (7 * a)) % 729 = 104 := by
    rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]
  have h2 : (728 * a) % 729 = 104 := by
    have : 728 * a = 104 * (7 * a) := by ring
    rw [this, h1]
  have h3 : (728 * a + a) % 729 = 0 := by
    have : 728 * a + a = 729 * a := by ring
    rw [this, Nat.mul_mod_right]
  rw [Nat.add_mod, h2, Nat.mod_eq_of_lt ha] at h3
  omega

private theorem low6_has_zero :
    ∀ r, 1 ≤ r → r ≤ 6 → ∃ i < 6, (((r * 625) % 729) / 3 ^ i) % 3 = 0 := by decide

private theorem top4_bad_has_zero :
    ∀ q ∈ ([11, 12, 23, 24, 34, 35, 46, 47, 57, 58, 69] : List ℕ),
      ∃ s < 4, (q / 3 ^ s) % 3 = 0 := by decide

private theorem top4_q_cases (P m r q : ℕ) (hm : m < P) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (hlo : 7 * q * P ≤ 7 * m + (81 * r) * P + r)
    (hhi : 7 * m + (81 * r) * P + r < 7 * (q + 1) * P) :
    (q ∈ ([11, 12, 23, 24, 34, 35, 46, 47, 57, 58, 69] : List ℕ)) ∨ (r = 6 ∧ q = 70) := by
  have hq_lo : 81 * r < 7 * (q + 1) := by
    have h1 : (81 * r) * P < (7 * (q + 1)) * P := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hq_hi : 7 * q < 81 * r + 7 := by
    have h1 : 7 * m + r < 7 * P := by omega
    have h2 : (81 * r + 7) * P = (81 * r) * P + 7 * P := by ring
    have h3 : (7 * q) * P < (81 * r + 7) * P := by omega
    exact Nat.lt_of_mul_lt_mul_right h3
  have hcases : (q = 11 ∨ q = 12 ∨ q = 23 ∨ q = 24 ∨ q = 34 ∨ q = 35 ∨
      q = 46 ∨ q = 47 ∨ q = 57 ∨ q = 58 ∨ q = 69) ∨ (r = 6 ∧ q = 70) := by
    interval_cases r <;> omega
  rcases hcases with hq | hrq
  · left
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact Or.inr hrq

private theorem base3_r6_q70_impossible (t P B n m : ℕ)
    (hP_def : P = 3 ^ (6 * t + 5)) (hP_ge : 243 ≤ P)
    (hB_def : B = 3 ^ (6 * t + 9)) (hB_eq : B = 81 * P)
    (h7n : 7 * n = B + 1) (hm1 : 1 ≤ m) (hm_lt : m < P)
    (hlow_lt : m + 6 * n < B)
    (hq70 : (m + 6 * n) / P = 70)
    (hz : Zeroless 3 ((m + 6 * n) + B * m)) : False := by
  have hP_pos : 0 < P := by omega
  let rem := (m + 6 * n) % P
  have hrem_lt : rem < P := Nat.mod_lt (m + 6 * n) hP_pos
  have hrem_lt_pow : rem < 3 ^ (6 * t + 5) := hP_def ▸ hrem_lt
  have hsplit_rem : m + 6 * n = rem + P * 70 := by
    have hdm := Nat.div_add_mod (m + 6 * n) P
    rw [hq70] at hdm
    omega
  have h7rem : 7 * rem + 4 * P = 7 * m + 6 := by
    have h1 : 7 * (m + 6 * n) = 7 * m + 6 * (7 * n) := by ring
    omega
  have hrem_nz : ∀ d ∈ paddedDigits 3 (6 * t + 5) rem, 1 ≤ d := by
    intro d hd
    rw [List.mem_iff_getElem] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have hi_lt : i < 6 * t + 5 := by
      rwa [paddedDigits_length (by decide) hrem_lt_pow] at hi
    rw [paddedDigits_getElem_eq_div_mod (by decide) hrem_lt_pow hi_lt]
    by_contra h0
    have hzero_rem : (rem / 3 ^ i) % 3 = 0 := by omega
    have hzero_full : ((m + 6 * n) / 3 ^ i) % 3 = 0 := by
      rw [hsplit_rem]
      have hpow_dvd : 3 ^ i ∣ P := by
        rw [hP_def]; exact Nat.pow_dvd_pow 3 (by omega)
      have hdiv_add : (rem + P * 70) / 3 ^ i = rem / 3 ^ i + (P / 3 ^ i) * 70 := by
        obtain ⟨c, hc⟩ := hpow_dvd
        have h1 : P / 3 ^ i = c := by
          rw [hc, Nat.mul_div_cancel_left c (by positivity)]
        rw [h1, hc, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      have h3dvd : 3 ∣ P / 3 ^ i := by
        have h1 : 3 ^ (i + 1) ∣ P := by
          rw [hP_def]; exact Nat.pow_dvd_pow 3 (by omega)
        obtain ⟨c, hc⟩ := h1
        have h2 : P / 3 ^ i = 3 * c := by
          have : P = 3 ^ i * (3 * c) := by rw [hc, pow_succ]; ring
          rw [this, Nat.mul_div_cancel_left _ (by positivity)]
        rw [h2]; exact dvd_mul_right 3 c
      rw [hdiv_add, Nat.add_mod, hzero_rem, zero_add]
      obtain ⟨c, hc⟩ := h3dvd
      have hmul3 : (P / 3 ^ i) * 70 = 3 * (c * 70) := by rw [hc]; ring
      rw [hmul3]
      omega
    have hlow_lt' : m + 6 * n < 3 ^ (6 * t + 9) := hB_def ▸ hlow_lt
    have hz' : Zeroless 3 ((m + 6 * n) + 3 ^ (6 * t + 9) * m) := hB_def ▸ hz
    exact not_zeroless_of_padded_zero_digit (b := 3) (d := 6 * t + 9) (by decide)
      hlow_lt' hm1 (by omega) hzero_full hz'
  have hrem_ge : repunit 3 (6 * t + 5) ≤ rem := by
    have := ofDigits_ge_repunit_of_all_pos (b := 3) hrem_nz
    rwa [paddedDigits_length (by decide) hrem_lt_pow, ofDigits_paddedDigits] at this
  have hrep3 : 2 * repunit 3 (6 * t + 5) = P - 1 := by
    have := mul_sub_one_repunit 3 (6 * t + 5) (by decide)
    rw [← hP_def] at this
    omega
  omega

private theorem dvd_729_three_pow (t : ℕ) : 729 ∣ 3 ^ (6 * t + 9) := by
  refine ⟨3 ^ (6 * t + 3), ?_⟩
  rw [show 6 * t + 9 = 6 + (6 * t + 3) by omega, pow_add (3 : ℕ) 6 (6 * t + 3)]
  norm_num

/-- Theorem 4(b), multipliers `1 ≤ r ≤ 6`: the low six base-3 digits of `r * n` contain a
zero, since `n ≡ 625 (mod 729)`. -/
private theorem base3_fail_low (B n r : ℕ) (h729 : 729 ∣ B) (h7n : 7 * n = B + 1)
    (hn_ge : 2812 ≤ n) (hr1 : 1 ≤ r) (hr6 : r ≤ 6) : ¬ Zeroless 3 (r * n) := by
  intro hz
  have h7n_mod : (7 * (n % 729)) % 729 = 1 := by
    obtain ⟨c, hc⟩ := h729
    omega
  have hn_mod : n % 729 = 625 := mod_729_unique (n % 729) (Nat.mod_lt n (by omega)) h7n_mod
  have hrn_mod : (r * n) % 729 = (r * 625) % 729 := by
    interval_cases r <;> omega
  obtain ⟨i, hi, hi0⟩ := low6_has_zero r hr1 hr6
  have hpow6 : (3 : ℕ) ^ 6 = 729 := by norm_num
  have hrn_ge : 3 ^ 6 ≤ r * n := by
    have h1 : n ≤ r * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hqpos : 0 < (r * n) / 3 ^ 6 := Nat.div_pos hrn_ge (by positivity)
  have hsplit : r * n = (r * n) % 3 ^ 6 + 3 ^ 6 * ((r * n) / 3 ^ 6) :=
    (Nat.mod_add_div (r * n) (3 ^ 6)).symm
  rw [hsplit] at hz
  have hzero' : ((r * n) % 3 ^ 6 / 3 ^ i) % 3 = 0 := by
    rw [hpow6, hrn_mod]
    exact hi0
  exact not_zeroless_of_padded_zero_digit (b := 3) (d := 6) (by decide)
    (Nat.mod_lt _ (by positivity)) hqpos hi hzero' hz

/-- Theorem 4(b), `k = 7m` with `1 ≤ m < P`: digit `6t + 8` of the low block `m` is `0`. -/
private theorem base3_fail_r_zero (t P B m : ℕ) (hP_def : P = 3 ^ (6 * t + 5))
    (hB_def : B = 3 ^ (6 * t + 9)) (hB_eq : B = 81 * P) (hP_ge : 243 ≤ P)
    (hm1 : 1 ≤ m) (hm_lt : m < P) : ¬ Zeroless 3 (m + B * m) := by
  intro hz
  have hP_lt : P < 3 ^ (6 * t + 8) := by
    rw [hP_def]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt_top : m < 3 ^ (6 * t + 8) := by omega
  have hzero : (m / 3 ^ (6 * t + 8)) % 3 = 0 := by
    rw [Nat.div_eq_of_lt hlt_top, Nat.zero_mod]
  have hm_lt_B : m < 3 ^ (6 * t + 9) := by
    rw [← hB_def]; omega
  have hz' : Zeroless 3 (m + 3 ^ (6 * t + 9) * m) := by
    rw [← hB_def]; exact hz
  exact not_zeroless_of_padded_zero_digit (b := 3) (d := 6 * t + 9) (by decide)
    hm_lt_B hm1 (by omega) hzero hz'

/-- Theorem 4(b), `k = 7m + r` with `1 ≤ m < P` and `1 ≤ r ≤ 6`: the top four digits
`q = (m + r n) / P` of the low block either contain a `0` or force the `r = 6, q = 70` carry
contradiction. -/
private theorem base3_fail_high (t P B n m r : ℕ) (hP_def : P = 3 ^ (6 * t + 5))
    (hP_ge : 243 ≤ P) (hB_def : B = 3 ^ (6 * t + 9)) (hB_eq : B = 81 * P)
    (h7n : 7 * n = B + 1) (hm1 : 1 ≤ m) (hm_lt : m < P) (hr1 : 1 ≤ r) (hr6 : r ≤ 6)
    (hlow_lt : m + r * n < B) : ¬ Zeroless 3 ((m + r * n) + B * m) := by
  intro hz
  obtain ⟨q, hq_def⟩ : ∃ q, q = (m + r * n) / P := ⟨_, rfl⟩
  have h1 : q * P ≤ m + r * n := by rw [hq_def]; exact Nat.div_mul_le_self (m + r * n) P
  have h2 : m + r * n < (q + 1) * P := by
    have hdiv := Nat.div_add_mod (m + r * n) P
    have hrem := Nat.mod_lt (m + r * n) (by omega : 0 < P)
    rw [← hq_def, mul_comm P q] at hdiv
    rw [Nat.add_mul, one_mul]
    omega
  have h7expr : 7 * (m + r * n) = 7 * m + (81 * r) * P + r := by
    calc 7 * (m + r * n)
        = 7 * m + r * (7 * n) := by ring
      _ = 7 * m + r * (81 * P + 1) := by rw [h7n, hB_eq]
      _ = 7 * m + (81 * r) * P + r := by ring
  have hlo : 7 * q * P ≤ 7 * m + (81 * r) * P + r := by
    have hmul := Nat.mul_le_mul_left 7 h1
    linarith
  have hhi : 7 * m + (81 * r) * P + r < 7 * (q + 1) * P := by
    have hmul := Nat.mul_lt_mul_of_pos_left h2 (by decide : 0 < 7)
    linarith
  rcases top4_q_cases P m r q hm_lt hr1 hr6 hlo hhi with hq_bad | ⟨hr_eq6, hq70⟩
  · obtain ⟨s, hs4, hs0⟩ := top4_bad_has_zero q hq_bad
    have hdiv_eq : (m + r * n) / 3 ^ (6 * t + 5 + s) = q / 3 ^ s := by
      rw [pow_add (3 : ℕ) (6 * t + 5) s, ← Nat.div_div_eq_div_mul, ← hP_def, ← hq_def]
    have hzero : ((m + r * n) / 3 ^ (6 * t + 5 + s)) % 3 = 0 := by
      rw [hdiv_eq]; exact hs0
    have hlow_lt' : m + r * n < 3 ^ (6 * t + 9) := by
      rw [← hB_def]; exact hlow_lt
    have hz' : Zeroless 3 ((m + r * n) + 3 ^ (6 * t + 9) * m) := by
      rw [← hB_def]; exact hz
    exact not_zeroless_of_padded_zero_digit (b := 3) (d := 6 * t + 9) (by decide)
      hlow_lt' hm1 (by omega) hzero hz'
  · subst hr_eq6
    have hq70' : (m + 6 * n) / P = 70 := by rw [← hq_def, hq70]
    exact base3_r6_q70_impossible t P B n m hP_def hP_ge hB_def hB_eq h7n hm1 hm_lt hlow_lt
      hq70' hz

/-- Theorem 4(b) setup: `P = 3^(6t+5)`, `B = 3^(6t+9) = 81 P`, `729 ∣ B`, `7 n = B + 1`. -/
private theorem base3_setup (t : ℕ) :
    ∃ P B n, P = 3 ^ (6 * t + 5) ∧ B = 3 ^ (6 * t + 9) ∧ B = 81 * P ∧ 243 ≤ P ∧
      729 ∣ B ∧ 7 * n = B + 1 := by
  have hdvd7 : 7 ∣ 3 ^ (6 * t + 9) + 1 := seven_dvd_three_pow_add_one t
  refine ⟨3 ^ (6 * t + 5), 3 ^ (6 * t + 9), (3 ^ (6 * t + 9) + 1) / 7, rfl, rfl, ?_, ?_,
    dvd_729_three_pow t, Nat.mul_div_cancel' hdvd7⟩
  · rw [show 6 * t + 9 = (6 * t + 5) + 4 by omega, pow_add (3 : ℕ) (6 * t + 5) 4]
    ring
  · exact le_trans (by decide : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Theorem 4(b): `n = (B + 1) / 7` is at least `2812` and is not divisible by `3`. -/
private theorem base3_n_facts (P B n : ℕ) (hB_eq : B = 81 * P) (hP_ge : 243 ≤ P)
    (h729 : 729 ∣ B) (h7n : 7 * n = B + 1) : 2812 ≤ n ∧ ¬ 3 ∣ n := by
  refine ⟨by clear h729; omega, ?_⟩
  intro h3n
  have h3B : 3 ∣ B := Nat.dvd_trans (by norm_num : 3 ∣ 729) h729
  have h3_7n : 3 ∣ 7 * n := dvd_mul_of_dvd_right h3n 7
  rw [h7n] at h3_7n
  have h31 : 3 ∣ 1 := (Nat.dvd_add_right h3B).mp h3_7n
  exact absurd h31 (by decide)

/-- Theorem 4(b): no multiplier `0 < k < 7 P` makes `k * n` zeroless in base `3`, given the
low case `1 ≤ k ≤ 6`. -/
private theorem base3_no_k (t P B n : ℕ) (hP_def : P = 3 ^ (6 * t + 5)) (hP_ge : 243 ≤ P)
    (hB_def : B = 3 ^ (6 * t + 9)) (hB_eq : B = 81 * P) (h7n : 7 * n = B + 1)
    (hlow : ∀ r, 1 ≤ r → r ≤ 6 → ¬ Zeroless 3 (r * n)) :
    ∀ k, 0 < k → k < 7 * P → ¬ Zeroless 3 (k * n) := by
  intro k hk0 hklt
  obtain ⟨m, r, rfl, hr_lt⟩ : ∃ m r, k = 7 * m + r ∧ r < 7 :=
    ⟨k / 7, k % 7, (Nat.div_add_mod k 7).symm, Nat.mod_lt k (by omega)⟩
  have hm_lt : m < P := by omega
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · subst hm0
    rw [show (7 * 0 + r) * n = r * n by ring]
    exact hlow r (by omega) (by omega)
  · have hblock : (7 * m + r) * n = (m + r * n) + B * m := by
      have h1 : (7 * m + r) * n = m * (7 * n) + r * n := by ring
      rw [h1, h7n]
      ring
    have hlow_lt : m + r * n < B := by
      have hrn_le : r * n ≤ 6 * n := Nat.mul_le_mul_right n (by omega)
      omega
    rw [hblock]
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · subst hr0
      rw [zero_mul, add_zero]
      exact base3_fail_r_zero t P B m hP_def hB_def hB_eq hP_ge (by omega) hm_lt
    · exact base3_fail_high t P B n m r hP_def hP_ge hB_def hB_eq h7n (by omega) hm_lt
        (by omega) (by omega) hlow_lt

/-- Theorem 4(b): with no zeroless multiplier below `7 P`, `C(3)` fails at `n`. -/
private theorem base3_not_holdsC (P B n : ℕ) (hB_eq : B = 81 * P) (h7n : 7 * n = B + 1)
    (hno_k : ∀ k, 0 < k → k < 7 * P → ¬ Zeroless 3 (k * n)) : ¬ HoldsC 3 n := by
  rintro ⟨k, ⟨hk0, hkz, _⟩, hle, _⟩
  have hk_ge : 7 * P ≤ k := by
    by_contra hlt
    exact hno_k k hk0 (by omega) hkz
  clear hno_k hkz
  omega

/-- **Theorem 4(b) (Base-3 infinite failures):** For every `t : ℕ`, `n = (3^(6t + 9) + 1) / 7`
is an admissible integer with no base-3 zeroless multiple `k * n` for `0 < k < 7 * 3^(6t + 5)`,
so `C(3)` fails at `n`. -/
theorem base3_infinite_failures (t : ℕ) :
    ∃ n, 7 * n = 3 ^ (6 * t + 9) + 1 ∧ 3 < n ∧ ¬ 3 ∣ n ∧
      (∀ k, 0 < k → k < 7 * 3 ^ (6 * t + 5) → ¬ Zeroless 3 (k * n)) ∧ ¬ HoldsC 3 n := by
  obtain ⟨P, B, n, hP_def, hB_def, hB_eq, hP_ge, h729, h7n⟩ := base3_setup t
  obtain ⟨hn_ge, hndvd3⟩ := base3_n_facts P B n hB_eq hP_ge h729 h7n
  have hno_k := base3_no_k t P B n hP_def hP_ge hB_def hB_eq h7n
    (fun r hr1 hr6 => base3_fail_low B n r h729 h7n hn_ge hr1 hr6)
  refine ⟨n, by rw [h7n, hB_def], lt_of_lt_of_le (by decide : 3 < 2812) hn_ge, hndvd3,
    by rw [← hP_def]; exact hno_k, base3_not_holdsC P B n hB_eq h7n hno_k⟩

end ZerolessMultipleExtremalBounds
