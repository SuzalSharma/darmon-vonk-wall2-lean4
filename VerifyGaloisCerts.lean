/-
  VerifyGaloisCerts.lean
  Axiom audit for the 4 Wall 2 dihedral Galois and ramification certificate
  modules on branch next/wall2-galois-certs (PR #1).

  Usage (from repo root):
      lake env lean VerifyGaloisCerts.lean

  Expected output: every theorem below depends only on standard Lean 4 axioms
  (propext, Classical.choice, Quot.sound).
-/

import Bsd389a1.DarmonVonkH817D5GaloisCert
import Bsd389a1.DarmonVonkH1756D5GaloisCert
import Bsd389a1.DarmonVonkH4348D7GaloisCert
import Bsd389a1.DarmonVonkH5176D7GaloisCert

open Bsd389a1

-- 1. DarmonVonkH817D5GaloisCert (H_817+, D_5 quintic)
section H817D5GaloisCert
#print axioms g5_817_mod5_factorization
#print axioms g5_817_mod7_factorization
#print axioms g5_817_mod19_ramification
#print axioms g5_817_mod43_ramification
#print axioms g5_817_D5_galois_cert
end H817D5GaloisCert

-- 2. DarmonVonkH1756D5GaloisCert (H_1756+, D_5 quintic)
section H1756D5GaloisCert
#print axioms g5_1756_mod7_factorization
#print axioms g5_1756_mod11_factorization
#print axioms g5_1756_mod439_ramification
#print axioms g5_1756_D5_galois_cert
end H1756D5GaloisCert

-- 3. DarmonVonkH4348D7GaloisCert (H_4348+, D_7 septic)
section H4348D7GaloisCert
#print axioms g7_4348_mod5_factorization
#print axioms g7_4348_mod1087_ramification
#print axioms g7_4348_D7_galois_cert
end H4348D7GaloisCert

-- 4. DarmonVonkH5176D7GaloisCert (H_5176+, D_7 septic)
section H5176D7GaloisCert
#print axioms g7_5176_mod7_factorization
#print axioms g7_5176_mod11_factorization
#print axioms g7_5176_mod647_ramification
#print axioms g7_5176_D7_galois_cert
end H5176D7GaloisCert
