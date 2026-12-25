/-
  VerifyWall2.lean
  Axiom audit for the 8 Wall 2 Darmon–Vonk Lean 4 modules cited in README.md
  and paper/main.tex.

  Usage (from repo root):
      lake env lean VerifyWall2.lean

  Expected output: every theorem below depends only on standard Lean 4 axioms
  (propext, Classical.choice, Quot.sound).
-/

import Bsd389a1.DarmonVonkH473CrossPrimeP5
import Bsd389a1.DarmonVonkH4757CrossPrimeP5
import Bsd389a1.DarmonVonkH817CrossPrimeP7
import Bsd389a1.DarmonVonkH11021CrossPrimeP7
import Bsd389a1.DarmonVonkH817MonogenicQuintic
import Bsd389a1.DarmonVonkH4348Septic
import Bsd389a1.DarmonVonkH1756P7OnlyQuintic
import Bsd389a1.DarmonVonkH5176P7OnlySeptic

open Bsd389a1

-- 1. DarmonVonkH473CrossPrimeP5 (D = 473, p = 3, 5)
section H473CrossPrimeP5
open Bsd389a1.CrossPrimeP5
#print axioms sixway_H473_cross_prime_isomorphism
#print axioms f5p_473_y5p_of_t_eq_zero
#print axioms f5m_473_y5m_of_t_eq_zero
#print axioms lc_f5p_473_factor
#print axioms lc_f5m_473_factor
#print axioms disc_f5p_473
#print axioms disc_f5m_473
end H473CrossPrimeP5

-- 2. DarmonVonkH4757CrossPrimeP5 (D = 4757, p = 3, 5)
section H4757CrossPrimeP5
#print axioms cross_prime_D5_H4757_isomorphism
#print axioms f3p_4757_y3p_of_t_eq_zero
#print axioms f5p_4757_y5p_of_t_eq_zero
#print axioms lc_f3p_4757_factor
#print axioms lc_f5p_4757_factor
end H4757CrossPrimeP5

-- 3. DarmonVonkH817CrossPrimeP7 (D = 817, p = 7; H_689+ D_4 mirror quartic)
section H817CrossPrimeP7
#print axioms f7p_817_y7p_of_t_eq_zero
#print axioms lc_f7p_817_factor
#print axioms g4_mirror_root_isUnit
#print axioms g4_mirror_irreducible_rat
#print axioms g4_mirror_discriminant
#print axioms g4_mirror_totally_real
end H817CrossPrimeP7

-- 4. DarmonVonkH11021CrossPrimeP7 (D = 11021, p = 7)
section H11021CrossPrimeP7
#print axioms f7p_11021_y7p_of_t_eq_zero
#print axioms lc_f7p_11021_factor
end H11021CrossPrimeP7

-- 5. DarmonVonkH817MonogenicQuintic (D = 817, p = 5-only)
section H817MonogenicQuintic
#print axioms g5_817_root_isUnit
#print axioms g5_817_irreducible_rat
#print axioms g5_817_discriminant
#print axioms g5_817_totally_real
#print axioms g5_817_p5_only_witness
end H817MonogenicQuintic

-- 6. DarmonVonkH4348Septic (D = 4348, p = 5-only)
section H4348Septic
#print axioms g7_4348_irreducible_rat
#print axioms g7_4348_discriminant
#print axioms g7_4348_totally_real
#print axioms g7_4348_p5_only_witness
end H4348Septic

-- 7. DarmonVonkH1756P7OnlyQuintic (D = 1756, p = 7-only)
section H1756P7OnlyQuintic
#print axioms g5_1756_irreducible_rat
#print axioms g5_1756_discriminant
#print axioms g5_1756_totally_real
#print axioms H1756_p7_only_and_lc_witness
#print axioms F7p_1756_y7p_of_t_eq_zero
end H1756P7OnlyQuintic

-- 8. DarmonVonkH5176P7OnlySeptic (D = 5176, p = 7-only)
section H5176P7OnlySeptic
#print axioms g7_5176_irreducible_rat
#print axioms g7_5176_discriminant_value
#print axioms g7_5176_totally_real
#print axioms H5176_p7_only_and_gz_witness
end H5176P7OnlySeptic
