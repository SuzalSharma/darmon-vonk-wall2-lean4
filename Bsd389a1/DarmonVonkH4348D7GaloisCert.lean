import Bsd389a1.DarmonVonkH4348Septic

/-!
# Dihedral $D_7$ Galois & Ramification Certificates for $H_{4348}^+$

Formalizes explicit Frobenius and ramification factorization certificates for the
$p = 5$-only cyclic septic generator
  `g7_4348_int(X) := X^7 + X^6 - 19*X^5 - 25*X^4 + 76*X^3 + 126*X^2 - 16*X - 64`
of $H_{4348}^+$ ($D = 4348 = 4 \cdot 1087$, $\mathrm{Gal} \cong D_7$):

1. `g7_4348_mod5_factorization`: over `ZMod 5`,
   `(X - 1) * (X - 2)^2 * (X^2 + 2*X - 2) * (X^2 - X + 2)` with both quadratics irreducible
   and distinct and linear roots distinct.
2. `g7_4348_mod1087_ramification`: over `ZMod 1087`,
   `(X + 497) * (X + 526)^2 * (X - 450)^2 * (X - 324)^2` with four pairwise distinct roots
   (`1·2²·2²` ramification above $1087$).
3. `g7_4348_D7_galois_cert`: summary theorem bundling the discriminant
   `2104304440115200 = 160^2 * 4348^3 = 2^16 * 5^2 * 1087^3`, irreducibility mod 3,
   mod 5 factorization, and `1·2²·2²` ramification at 1087.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH4348D7GaloisCert

private lemma map_zmod_eq_of_eq_add_mul {p : ℕ} (f g q : Polynomial ℤ)
    (h : f = g + (p : Polynomial ℤ) * q) :
    f.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) := by
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast,
    ZMod.natCast_self] using hm

private lemma quad_irreducible_of_no_roots {F : Type*} [Field F]
    (p : Polynomial F) (hp : p.natDegree = 2) (hroots : ∀ a : F, p.eval a ≠ 0) :
    Irreducible p := by
  have hne0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hp; norm_num at hp
  refine ⟨fun hu => by have h0 : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro q r hqr
  by_contra hnu
  rw [not_or] at hnu
  have hq0 : q ≠ 0 := left_ne_zero_of_mul (hqr ▸ hne0)
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hqr ▸ hne0)
  have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero (fun h =>
    hnu.1 (Polynomial.isUnit_iff.mpr ⟨q.coeff 0, by
      have := leadingCoeff_ne_zero.mpr hq0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
      simpa using isUnit_iff_ne_zero.mpr this⟩))
  have hr_pos : 0 < r.natDegree := Nat.pos_of_ne_zero (fun h =>
    hnu.2 (Polynomial.isUnit_iff.mpr ⟨r.coeff 0, by
      have := leadingCoeff_ne_zero.mpr hr0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] at this ⊢
      simpa using isUnit_iff_ne_zero.mpr this⟩))
  have hsum : q.natDegree + r.natDegree = 2 := by rw [← natDegree_mul hq0 hr0, ← hqr, hp]
  have hq1 : q.natDegree = 1 := by omega
  obtain ⟨a, ha⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
  exact hroots a (by rw [hqr, eval_mul, ha, zero_mul])

/-! ### 1. Mod-5 Factorization (Inertia Reflection Witness with Inessential Factor at `p = 5`) -/

theorem g7_4348_mod5_factorization :
    g7_4348_int.map (Int.castRingHom (ZMod 5)) =
      (X - 1) * (X - 2) ^ 2 * (X ^ 2 + 2 * X - 2) * (X ^ 2 - X + 2) ∧
    Irreducible (X - 1 : Polynomial (ZMod 5)) ∧
    Irreducible (X - 2 : Polynomial (ZMod 5)) ∧
    Irreducible (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 5)) ∧
    Irreducible (X ^ 2 - X + 2 : Polynomial (ZMod 5)) ∧
    (1 : ZMod 5) ≠ 2 ∧
    (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 5)) ≠ X ^ 2 - X + 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 5) g7_4348_int
      ((X - 1) * (X - 2) ^ 2 * (X ^ 2 + 2 * X - 2) * (X ^ 2 - X + 2))
      (X ^ 6 - 4 * X ^ 5 - 9 * X ^ 4 + 26 * X ^ 3 + 10 * X ^ 2 + 8 * X - 16)
      (by unfold g7_4348_int; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] using h
  · simpa using (irreducible_X_sub_C (1 : ZMod 5))
  · exact irreducible_X_sub_C (2 : ZMod 5)
  · refine quad_irreducible_of_no_roots (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 5))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 - X + 2 : Polynomial (ZMod 5))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 5)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert

/-! ### 2. Mod-1087 Ramification Factorization (`1 · 2² · 2²`) -/

theorem g7_4348_mod1087_ramification :
    g7_4348_int.map (Int.castRingHom (ZMod 1087)) =
      (X + 497) * (X + 526) ^ 2 * (X - 450) ^ 2 * (X - 324) ^ 2 ∧
    ((-497 : ZMod 1087) ≠ -526 ∧ (-497 : ZMod 1087) ≠ 450 ∧ (-497 : ZMod 1087) ≠ 324 ∧
      (-526 : ZMod 1087) ≠ 450 ∧ (-526 : ZMod 1087) ≠ 324 ∧ (450 : ZMod 1087) ≠ 324) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h := map_zmod_eq_of_eq_add_mul (p := 1087) g7_4348_int
    ((X + 497) * (X + 526) ^ 2 * (X - 450) ^ 2 * (X - 324) ^ 2)
    (651 * X ^ 5 - 49503 * X ^ 4 - 157223324 * X ^ 3 + 23042548242 * X ^ 2 +
      12915750630032 * X - 2689139803041472)
    (by unfold g7_4348_int; ring)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_ofNat] using h

/-! ### 3. Summary $D_7$ Galois & Ramification Certificate -/

theorem g7_4348_D7_galois_cert :
    ((2104304440115200 : ℤ) = 160 ^ 2 * 4348 ^ 3 ∧
      (2104304440115200 : ℤ) = 2 ^ 16 * 5 ^ 2 * 1087 ^ 3 ∧
      Nat.Prime 1087) ∧
    Irreducible (g7_4348_int.map (Int.castRingHom (ZMod 3))) ∧
    (g7_4348_int.map (Int.castRingHom (ZMod 5)) =
        (X - 1) * (X - 2) ^ 2 * (X ^ 2 + 2 * X - 2) * (X ^ 2 - X + 2) ∧
      Irreducible (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 5)) ∧
      Irreducible (X ^ 2 - X + 2 : Polynomial (ZMod 5)) ∧
      (1 : ZMod 5) ≠ 2 ∧
      (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 5)) ≠ X ^ 2 - X + 2) ∧
    (g7_4348_int.map (Int.castRingHom (ZMod 1087)) =
        (X + 497) * (X + 526) ^ 2 * (X - 450) ^ 2 * (X - 324) ^ 2 ∧
      (-497 : ZMod 1087) ≠ -526 ∧ (-497 : ZMod 1087) ≠ 450 ∧ (-497 : ZMod 1087) ≠ 324 ∧
      (-526 : ZMod 1087) ≠ 450 ∧ (-526 : ZMod 1087) ≠ 324 ∧ (450 : ZMod 1087) ≠ 324) := by
  have ⟨_, _, hdisc1, hdisc2, hp1087⟩ := g7_4348_discriminant
  have h5 := g7_4348_mod5_factorization
  have h1087 := g7_4348_mod1087_ramification
  exact ⟨⟨hdisc1, hdisc2, hp1087⟩,
    g7_4348_irreducible_mod_3,
    ⟨h5.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2⟩,
    h1087⟩

end DarmonVonkH4348D7GaloisCert

end Bsd389a1
