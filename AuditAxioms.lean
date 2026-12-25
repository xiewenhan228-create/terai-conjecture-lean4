module

public import TeraiConjecture
public import Solution

@[expose] public section

/-!
  # Formal Axiom & Kernel Soundness Audit (`AuditAxioms.lean`)
  Prints the exact kernel axiom footprint of all 11 `Challenge`/`Solution` theorems
  and internal core theorems (`Lean 4 v4.37.1`).
-/

-- 1. Seven completely unconditional theorems in Solution.lean:
#print axioms TeraiConjectureChallenge.chal_thm_parity_lock_5mod8
#print axioms TeraiConjectureChallenge.chal_prop_y_eq_two
#print axioms TeraiConjectureChallenge.chal_prop_z_eq_two
#print axioms TeraiConjectureChallenge.chal_prop_z_eq_six
#print axioms TeraiConjectureChallenge.chal_lemma_odd_prime_pow_sq_squeeze
#print axioms TeraiConjectureChallenge.chal_prop_radical_omega_b_le_two
#print axioms TeraiConjectureChallenge.chal_prop_radical_composite_c

-- 2. Four global Terai uniqueness theorems (explicitly parameterized by BHVLucas4kSpec):
#print axioms TeraiConjectureChallenge.chal_thm1_master_radical_terai
#print axioms TeraiConjectureChallenge.chal_thm2_omega_b_le_two_terai
#print axioms TeraiConjectureChallenge.chal_thm3_composite_c_unbounded_omega_b_terai
#print axioms TeraiConjectureChallenge.chal_cor4_prime_power_c_terai

-- 3. Additional internal unconditional reduction and divisibility theorems:
#print axioms TeraiConjecture.two_not_sq_mod_prime_3_or_5_mod8
#print axioms TeraiConjecture.terai_diagonal_lucas_reduction
#print axioms TeraiConjecture.terai_exponent_div_lock_unconditional
