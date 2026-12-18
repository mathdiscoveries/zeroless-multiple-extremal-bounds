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
# Theorem 0: Existence of Zeroless Multiples with At Most `n` Digits

Proves `exists_zeroless_multiple`: for every base `b ≥ 2` and positive integer `n` not
divisible by `b`, there exists a minimal zeroless multiplier `k` (`IsMinZerolessMult b n k`)
with `(Nat.digits b (k * n)).length ≤ n`.
-/

@[expose] public section

namespace ZerolessMultipleExtremalBounds

/-- Factor `n = s * m` with `Nat.Coprime m b` and every prime factor of `s` dividing `b`. -/
private theorem factor_split_base (b n : ℕ) (hn : 1 ≤ n) :
    ∃ s m, n = s * m ∧ 1 ≤ s ∧ 1 ≤ m ∧ Nat.Coprime m b ∧
      (∀ p, Nat.Prime p → p ∣ s → p ∣ b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hcop : Nat.Coprime n b
    · refine ⟨1, n, (one_mul n).symm, le_rfl, hn, hcop, ?_⟩
      intro p hp hp1
      exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
    · have hg1 : 1 < Nat.gcd n b := by
        have hpos : 0 < Nat.gcd n b := Nat.gcd_pos_of_pos_left b hn
        have hne : Nat.gcd n b ≠ 1 := hcop
        omega
      set g := Nat.gcd n b
      have hgn : g ∣ n := Nat.gcd_dvd_left n b
      have hgb : g ∣ b := Nat.gcd_dvd_right n b
      have hlt : n / g < n := Nat.div_lt_self hn hg1
      have hpos : 1 ≤ n / g := by
        obtain ⟨q, hq⟩ := hgn
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq'
          · simp at hq; omega
          · exact hq'
        have : n / g = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
        omega
      obtain ⟨s', m, hsm, hs'1, hm1, hmcop, hs'p⟩ := ih (n / g) hlt hpos
      refine ⟨g * s', m, ?_, Nat.mul_pos (by omega) hs'1, hm1, hmcop, ?_⟩
      · rw [mul_assoc, ← hsm, Nat.mul_div_cancel' hgn]
      · intro p hp hpgs
        rcases hp.dvd_mul.mp hpgs with hpg | hps'
        · exact dvd_trans hpg hgb
        · exact hs'p p hp hps'

/-- If every prime factor of `s ≥ 1` divides `b ≥ 2`, then `s ∣ b ^ s`. -/
private theorem dvd_pow_self_of_prime_dvd (b s : ℕ) (hs : 1 ≤ s)
    (hprime : ∀ p, Nat.Prime p → p ∣ s → p ∣ b) : s ∣ b ^ s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hs1 : s = 1
    · subst hs1; exact one_dvd _
    · have hgt : 1 < s := by omega
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
      have hpb : p ∣ b := hprime p hp hps
      have hlt : s / p < s := Nat.div_lt_self hs hp.one_lt
      have hpos : 1 ≤ s / p := by
        obtain ⟨q, hq⟩ := hps
        have : s / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
        omega
      have hih : s / p ∣ b ^ (s / p) :=
        ih (s / p) hlt hpos (fun q hq hqd => hprime q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hps)))
      have hmul : s ∣ b ^ (s / p + 1) := by
        have h1 : p * (s / p) ∣ b * b ^ (s / p) := mul_dvd_mul hpb hih
        rwa [Nat.mul_div_cancel' hps, ← pow_succ'] at h1
      exact dvd_trans hmul (Nat.pow_dvd_pow b (by omega))

/-- For `s` with `¬ b ∣ s` and `d_i = gcd(s, b^i)`, build `i` nonzero base-`b` digits with
`d_i ∣ ofDigits b l`. -/
private theorem build_zeroless_prefix (b s : ℕ) (hb : 2 ≤ b) (hs : 1 ≤ s) (hndvd : ¬ b ∣ s) :
    ∀ i, ∃ l : List ℕ, l.length = i ∧ (∀ c ∈ l, 1 ≤ c ∧ c < b) ∧
      Nat.gcd s (b ^ i) ∣ Nat.ofDigits b l := by
  intro i
  induction i with
  | zero =>
    exact ⟨[], rfl, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨l, hlen, hbounds, hdvd⟩ := ih
    set d := Nat.gcd s (b ^ i)
    set d' := Nat.gcd s (b ^ (i + 1))
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hs
    have hd_dvd_d' : d ∣ d' :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.pow_dvd_pow b (Nat.le_succ i)))
    obtain ⟨u, hu⟩ := hdvd
    obtain ⟨w, hw⟩ := Nat.gcd_dvd_right s (b ^ i)
    obtain ⟨q, hq⟩ := hd_dvd_d'
    have hq_pos : 0 < q := by
      have hd'_pos : 0 < d' := Nat.gcd_pos_of_pos_left _ hs
      rcases Nat.eq_zero_or_pos q with rfl | hq'
      · simp at hq; omega
      · exact hq'
    have hq_dvd_b : q ∣ b := by
      have h1 : d' ∣ d * b := by
        have hsb : Nat.gcd (s * b) (b ^ i * b) = d * b := Nat.gcd_mul_right s b (b ^ i)
        rw [← hsb]
        refine Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right s b)) ?_
        rw [← pow_succ]
        exact Nat.gcd_dvd_right _ _
      rw [hq] at h1
      exact (mul_dvd_mul_iff_left (by omega : d ≠ 0)).mp h1
    have hq_lt_b : q < b := by
      have hle : q ≤ b := Nat.le_of_dvd (by omega) hq_dvd_b
      have hne : q ≠ b := by
        intro hqb
        have hbd' : b ∣ d' := by rw [hq, hqb]; exact dvd_mul_left b d
        exact hndvd (dvd_trans hbd' (Nat.gcd_dvd_left _ _))
      omega
    have hcop_wq : Nat.Coprime w q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpw : p ∣ w := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have h1 : d * p ∣ b ^ i := by rw [hw]; exact mul_dvd_mul_left d hpw
      have h2 : d * p ∣ s :=
        dvd_trans (show d * p ∣ d' by rw [hq]; exact mul_dvd_mul_left d hpq) (Nat.gcd_dvd_left _ _)
      have h3 : d * p ∣ d := Nat.dvd_gcd h2 h1
      have h4 : p ∣ 1 := by
        have h3' : d * p ∣ d * 1 := by simpa using h3
        exact (mul_dvd_mul_iff_left (by omega : d ≠ 0)).mp h3'
      exact hp.ne_one (Nat.dvd_one.mp h4)
    -- Solve u + e * w ≡ 0 [MOD q] with 1 ≤ e < b by pigeonhole / surjectivity on Fin q
    have hex_e : ∃ e, 1 ≤ e ∧ e < b ∧ q ∣ u + e * w := by
      let f : Fin q → Fin q := fun x => ⟨(u + x.1 * w) % q, Nat.mod_lt _ hq_pos⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hmod : (u + x.1 * w) % q = (u + y.1 * w) % q := congrArg Fin.val hxy
        have hle_eq : ∀ a b' : Fin q, a.1 ≤ b'.1 → (u + a.1 * w) % q = (u + b'.1 * w) % q → a = b' := by
          intro a b' hab hmod'
          have h1 : (u + a.1 * w) + (b'.1 - a.1) * w = u + b'.1 * w := by
            have : a.1 * w + (b'.1 - a.1) * w = b'.1 * w := by
              rw [← add_mul, Nat.add_sub_cancel' hab]
            omega
          have h2 : (u + a.1 * w) + (b'.1 - a.1) * w ≡ u + a.1 * w [MOD q] := by
            rw [h1]; exact hmod'.symm
          have h3 : (b'.1 - a.1) * w ≡ 0 [MOD q] :=
            Nat.ModEq.add_left_cancel' (u + a.1 * w) (by simpa using h2)
          have hdvd_mul : q ∣ (b'.1 - a.1) * w := Nat.dvd_of_mod_eq_zero h3
          have hdvd_diff : q ∣ b'.1 - a.1 := hcop_wq.symm.dvd_of_dvd_mul_right hdvd_mul
          have hzero : b'.1 - a.1 = 0 := by
            by_contra hne
            have hle := Nat.le_of_dvd (by omega) hdvd_diff
            omega
          exact Fin.ext (by omega)
        rcases le_total x.1 y.1 with h | h
        · exact hle_eq x y h hmod
        · exact (hle_eq y x h hmod.symm).symm
      obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.mp hf_inj ⟨0, hq_pos⟩
      have hr_dvd : q ∣ u + r.1 * w := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hr)
      by_cases hr0 : r.1 = 0
      · refine ⟨q, hq_pos, hq_lt_b, ?_⟩
        rw [hr0, zero_mul, add_zero] at hr_dvd
        exact dvd_add hr_dvd (dvd_mul_right q w)
      · exact ⟨r.1, by omega, by omega, hr_dvd⟩
    obtain ⟨e, he1, heb, hedvd⟩ := hex_e
    refine ⟨l ++ [e], by simp [hlen], ?_, ?_⟩
    · intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hbounds c hc
      · exact ⟨he1, heb⟩
    · rw [ofDigits_append, hlen, hu, hw, hq]
      simp only [Nat.ofDigits, Nat.cast_id, mul_zero, add_zero]
      have : d * u + d * w * e = d * (u + e * w) := by ring
      rw [this]
      exact mul_dvd_mul_left d hedvd

/-- Concatenate `T` copies of a block `l` of length `v`: its base-`b` value is
`ofDigits b l * ∑_{i < T} (b ^ v) ^ i`. -/
private theorem ofDigits_flatten_replicate (b : ℕ) (l : List ℕ) (T : ℕ) :
    Nat.ofDigits b (List.replicate T l).flatten =
      Nat.ofDigits b l * ∑ i ∈ Finset.range T, (b ^ l.length) ^ i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.replicate_succ, List.flatten_cons, ofDigits_append, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

/-- Geometric sum pigeonhole: for `m ≥ 1` with `Nat.Coprime m Q`, there exists `1 ≤ T ≤ m`
such that `m ∣ ∑ i ∈ Finset.range T, Q ^ i`. -/
private theorem exists_repunit_dvd_of_coprime (m Q : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m Q) :
    ∃ T, 1 ≤ T ∧ T ≤ m ∧ m ∣ ∑ i ∈ Finset.range T, Q ^ i := by
  let G : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, Q ^ i
  let f : Fin (m + 1) → Fin m := fun t => ⟨G t.1 % m, Nat.mod_lt _ hm⟩
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨a, b', hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : G a.1 % m = G b'.1 % m := congrArg Fin.val hfab
  wlog hlt : a.1 < b'.1 generalizing a b'
  · have hgt : b'.1 < a.1 := by
      have hne : a.1 ≠ b'.1 := fun h => hab (Fin.ext h)
      omega
    exact this b' a hab.symm hfab.symm hmod.symm hgt
  refine ⟨b'.1 - a.1, by omega, by omega, ?_⟩
  have hsplit : G b'.1 = G a.1 + Q ^ a.1 * G (b'.1 - a.1) := by
    have hba : a.1 + (b'.1 - a.1) = b'.1 := by omega
    conv_lhs => rw [← hba]
    simp only [G, Finset.sum_range_add, pow_add, ← Finset.mul_sum]
  have hdvd_diff : m ∣ Q ^ a.1 * G (b'.1 - a.1) := by
    have h1 : G a.1 + Q ^ a.1 * G (b'.1 - a.1) ≡ G a.1 + 0 [MOD m] := by
      rw [add_zero, ← hsplit]; exact hmod.symm
    have h2 : Q ^ a.1 * G (b'.1 - a.1) ≡ 0 [MOD m] :=
      Nat.ModEq.add_left_cancel' (G a.1) h1
    exact Nat.dvd_of_mod_eq_zero h2
  exact (hcop.pow_right a.1).dvd_of_dvd_mul_left hdvd_diff

/-- **Theorem 0 (Existence and `n`-digit bound):** For every `b ≥ 2` and `n ≥ 1` not divisible
by `b`, there exists a minimal zeroless multiplier `k` (`IsMinZerolessMult b n k`) such that
`k * n` has at most `n` base-`b` digits. -/
theorem exists_zeroless_multiple (b n : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) (hndvd : ¬ b ∣ n) :
    ∃ k, IsMinZerolessMult b n k ∧ (Nat.digits b (k * n)).length ≤ n := by
  obtain ⟨s, m, hsm, hs1, hm1, hmcop, hsprime⟩ := factor_split_base b n hn
  have hs_ndvd : ¬ b ∣ s := fun h => hndvd (by rw [hsm]; exact dvd_mul_of_dvd_left h m)
  have hs_dvd_bs : s ∣ b ^ s := dvd_pow_self_of_prime_dvd b s hs1 hsprime
  obtain ⟨l, hlen, hbounds, hsdvd_y⟩ := build_zeroless_prefix b s hb hs1 hs_ndvd s
  have hsdvd : s ∣ Nat.ofDigits b l := by
    have hgcd : Nat.gcd s (b ^ s) = s := Nat.gcd_eq_left hs_dvd_bs
    rwa [hgcd] at hsdvd_y
  have hcop_mQ : Nat.Coprime m (b ^ s) := hmcop.pow_right s
  obtain ⟨T, hT1, hTm, hmdvd⟩ := exists_repunit_dvd_of_coprime m (b ^ s) hm1 hcop_mQ
  set L := (List.replicate T l).flatten
  have hLlen : L.length = T * s := by
    simp [L, List.length_flatten, hlen]
  have hLne : L ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hLlen] at this
    simp at this
    have : 0 < T * s := Nat.mul_pos hT1 hs1
    omega
  have hLbounds : ∀ c ∈ L, 1 ≤ c ∧ c < b := by
    intro c hc
    simp only [L, List.mem_flatten, List.mem_replicate] at hc
    obtain ⟨t, ⟨_, rfl⟩, hct⟩ := hc
    exact hbounds c hct
  have hLval : Nat.ofDigits b L = Nat.ofDigits b l * ∑ i ∈ Finset.range T, (b ^ s) ^ i := by
    have := ofDigits_flatten_replicate b l T
    simpa [L, hlen] using this
  have hndvd_L : n ∣ Nat.ofDigits b L := by
    rw [hsm, hLval]
    exact mul_dvd_mul hsdvd hmdvd
  obtain ⟨k0, hk0⟩ := hndvd_L
  have hLz := zeroless_of_ofDigits hb hLne hLbounds
  have hk0_pos : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with rfl | h
    · rw [mul_zero] at hk0; have := hLz.1.1; omega
    · exact h
  have hk0_z : Zeroless b (k0 * n) := by
    rw [mul_comm, ← hk0]; exact hLz.1
  obtain ⟨k, hk⟩ := exists_min_of_exists_zeroless ⟨k0, hk0_pos, hk0_z⟩
  refine ⟨k, hk, ?_⟩
  have hkle : k ≤ k0 := hk.2.2 k0 hk0_pos hk0_z
  have hprod_le : k * n ≤ Nat.ofDigits b L := by
    rw [hk0, mul_comm]; exact Nat.mul_le_mul_left n hkle
  have hLlt : Nat.ofDigits b L < b ^ L.length := by
    have hdig := hLz.2
    have hlt := lt_pow_digits_length (b := b) (m := Nat.ofDigits b L) hb
    rwa [hdig] at hlt
  have hLlen_le : L.length ≤ n := by
    rw [hLlen, hsm, mul_comm]
    exact Nat.mul_le_mul_left s hTm
  have hlt_bn : k * n < b ^ n :=
    lt_of_le_of_lt hprod_le (lt_of_lt_of_le hLlt (Nat.pow_le_pow_right (by omega) hLlen_le))
  exact digits_length_le_of_lt_pow hb hlt_bn

end ZerolessMultipleExtremalBounds
