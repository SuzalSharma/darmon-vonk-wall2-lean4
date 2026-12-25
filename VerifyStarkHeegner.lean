/-
  VerifyStarkHeegner.lean
  Axiom audit for the 7 Stark–Heegner / Darmon-point Lean 4 modules
  accompanying Paper 2 (curves 11a1, 17a1, 19a1; D_4 fields H_145^+, H_257^+, H_445^+).

  Usage (from repo root):
      lake env lean VerifyStarkHeegner.lean

  Expected output: every theorem below depends only on standard Lean 4 axioms
  (propext, Classical.choice, Quot.sound).
-/

import Bsd389a1.StarkHeegnerD4H145Point
import Bsd389a1.StarkHeegner19a1D4H145Point
import Bsd389a1.StarkHeegner19a1D4H445Point
import Bsd389a1.StarkHeegner17a1ThreeCurveMilestone
import Bsd389a1.StarkHeegner17a1D4H445DualBranch
import Bsd389a1.StarkHeegnerGrossZagierSqrtLaw
import Bsd389a1.StarkHeegnerOddShaAndVanishing

open Bsd389a1

-- 1. StarkHeegnerD4H145Point (E11a1, H_145^+ D_4 quartic f145)
section SH_11a1_H145
#print axioms f145_irreducible_rat
#print axioms f145_totally_real
#print axioms f145_discriminant_value
#print axioms P_D4_on_E11a1
#print axioms P_D4_tau_on_E11a1
#print axioms P_D4_galois_negation
#print axioms P_145_on_E11a1
#print axioms P_305_on_E11a1
end SH_11a1_H145

-- 2. StarkHeegner19a1D4H145Point (E19a1, H_145^+ & H_257^+)
section SH_19a1_H145
#print axioms P_D4_on_E19a1
#print axioms P_D4_tau_on_E19a1
#print axioms P_D4_19a1_galois_negation
#print axioms g257_irreducible_rat
#print axioms g257_totally_real
#print axioms g257_disc_and_inert_19
#print axioms P_145_on_E19a1
#print axioms P_257_on_E19a1
#print axioms P_60_on_E19a1
#print axioms P_65_on_E19a1
#print axioms P_88_on_E19a1
#print axioms P_105_on_E19a1
end SH_19a1_H145

-- 3. StarkHeegner19a1D4H445Point (E19a1, H_445^+ D_4 quartic f445)
section SH_19a1_H445
#print axioms f445_irreducible_rat
#print axioms f445_totally_real
#print axioms f445_discriminant_value
#print axioms P_D4_H445_on_E19a1
#print axioms P_D4_H445_tau_on_E19a1
#print axioms P_D4_H445_galois_negation
end SH_19a1_H445

-- 4. StarkHeegner17a1ThreeCurveMilestone (E17a1 invariants, Gamma_0(17), GZ table)
section SH_17a1_Milestone
#print axioms curve_17a1_invariants
#print axioms gamma0_17_order2_matrices
#print axioms P_5_on_E17a1
#print axioms P_12_on_E17a1
#print axioms P_24_on_E17a1
#print axioms P_28_on_E17a1
#print axioms P_29_on_E17a1
#print axioms P_37_on_E17a1
#print axioms P_41_on_E17a1
#print axioms gz_sqrt_table_17a1
end SH_17a1_Milestone

-- 5. StarkHeegner17a1D4H445DualBranch (E17a1, H_445^+ dual branch g445_89)
section SH_17a1_H445_Dual
#print axioms g445_89_irreducible_rat
#print axioms g445_89_totally_real
#print axioms g445_89_discriminant_and_p17_split
#print axioms H445_dihedral_dual_branch_bridge
#print axioms P_D4_17a1_H445_on_E17a1
#print axioms P_D4_17a1_H445_tau_on_E17a1
#print axioms P_D4_17a1_H445_galois_negation
#print axioms P_445_trace_on_E17a1
end SH_17a1_H445_Dual

-- 6. StarkHeegnerGrossZagierSqrtLaw (height/log ratio laws & 11a1/19a1 tables)
section SH_GZ_Sqrt
#print axioms height_ratio_sq_identity
#print axioms log_ratio_pm_sqrt_of_height_ratio
#print axioms geodesic_unit_normalization_law
#print axioms gz_sqrt_table_11a1
#print axioms gz_sqrt_table_19a1
#print axioms ratio_collapse_11a1
#print axioms ratio_collapse_19a1
end SH_GZ_Sqrt

-- 7. StarkHeegnerOddShaAndVanishing (vanishing, odd Sha, D=2041 witness)
section SH_OddSha
#print axioms log_eq_zero_of_height_eq_zero
#print axioms log_eq_zero_of_L_alg_eq_zero
#print axioms log_ratio_sha_factorization
#print axioms gz_odd_sha_table_11a1
#print axioms gz_odd_sha_table_19a1
#print axioms cross_curve_D2041_witness
end SH_OddSha
