/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import ZerolessMultipleExtremalBounds

/-!
# Axiom Verification Audit (`ZerolessMultipleExtremalBounds.Verify`)

Prints the Lean 4 kernel axioms used by 100% of public theorems across
`ZerolessMultipleExtremalBounds`. A clean pure-kernel audit must show ONLY
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Defs.lean
#print axioms ZerolessMultipleExtremalBounds.repunit_zero
#print axioms ZerolessMultipleExtremalBounds.repunit_succ
#print axioms ZerolessMultipleExtremalBounds.repunit_succ'
#print axioms ZerolessMultipleExtremalBounds.repunit_pos
#print axioms ZerolessMultipleExtremalBounds.mul_sub_one_repunit
#print axioms ZerolessMultipleExtremalBounds.repunit_lt_pow
#print axioms ZerolessMultipleExtremalBounds.repunit_mono
#print axioms ZerolessMultipleExtremalBounds.ofDigits_append
#print axioms ZerolessMultipleExtremalBounds.ofDigits_replicate
#print axioms ZerolessMultipleExtremalBounds.ofDigits_pos_of_all_pos
#print axioms ZerolessMultipleExtremalBounds.ofDigits_lt_pow_length
#print axioms ZerolessMultipleExtremalBounds.lt_pow_digits_length
#print axioms ZerolessMultipleExtremalBounds.zeroless_of_ofDigits
#print axioms ZerolessMultipleExtremalBounds.digits_mul_repunit
#print axioms ZerolessMultipleExtremalBounds.digits_length_le_of_lt_pow
#print axioms ZerolessMultipleExtremalBounds.paddedDigits_length
#print axioms ZerolessMultipleExtremalBounds.paddedDigits_lt
#print axioms ZerolessMultipleExtremalBounds.ofDigits_paddedDigits
#print axioms ZerolessMultipleExtremalBounds.digits_getElem_eq_div_mod
#print axioms ZerolessMultipleExtremalBounds.paddedDigits_getElem_eq_div_mod
#print axioms ZerolessMultipleExtremalBounds.digits_block_concat
#print axioms ZerolessMultipleExtremalBounds.ofDigits_ge_repunit_of_all_pos
#print axioms ZerolessMultipleExtremalBounds.zeroless_imp_not_dvd
#print axioms ZerolessMultipleExtremalBounds.isMinZerolessMult_unique
#print axioms ZerolessMultipleExtremalBounds.exists_min_of_exists_zeroless
#print axioms ZerolessMultipleExtremalBounds.holdsC_of_strict_witness

-- Existence.lean
#print axioms ZerolessMultipleExtremalBounds.exists_zeroless_multiple

-- RepunitAndWindow.lean
#print axioms ZerolessMultipleExtremalBounds.repunit_family_min_mult
#print axioms ZerolessMultipleExtremalBounds.window_theorem
#print axioms ZerolessMultipleExtremalBounds.holdsC_of_zeroless
#print axioms ZerolessMultipleExtremalBounds.holdsC_lt_cube
#print axioms ZerolessMultipleExtremalBounds.holdsC_two_nonzero_digits
#print axioms ZerolessMultipleExtremalBounds.holdsC_digit_sum_le

-- Base2.lean
#print axioms ZerolessMultipleExtremalBounds.zeroless_base2_iff
#print axioms ZerolessMultipleExtremalBounds.base2_criterion
#print axioms ZerolessMultipleExtremalBounds.base2_least_failure

-- Base3.lean
#print axioms ZerolessMultipleExtremalBounds.isZeroless3Aux_iff
#print axioms ZerolessMultipleExtremalBounds.base3_least_failure
#print axioms ZerolessMultipleExtremalBounds.base3_infinite_failures

-- Observation.lean
#print axioms ZerolessMultipleExtremalBounds.divisor_family_cantor_gap
