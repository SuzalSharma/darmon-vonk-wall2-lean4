import Bsd389a1.DarmonVonkH5176P7OnlySeptic

/-!
# Dihedral $D_7$ Galois & Ramification Certificates for $H_{5176}^+$

Formalizes explicit Frobenius and ramification factorization certificates for the
$p = 7$-only cyclic septic generator
  `g7_5176(X) := X^7 - X^6 - 18*X^5 + 6*X^4 + 75*X^3 + 17*X^2 - 18*X + 2`
of $H_{5176}^+$ ($D = 5176 = 8 \cdot 647$, $\mathrm{Gal} \cong D_7$):

1. `g7_5176_mod7_factorization`: `[1, 2, 2, 2]` split over `ZMod 7`
   `(X + 2) * (X^2 + 2*X - 2) * (X^2 + 3*X - 1) * (X^2 - X - 3)` with all four factors
   irreducible and quadratics pairwise distinct.
2. `g7_5176_mod11_factorization`: `[1, 2, 2, 2]` split over `ZMod 11`
   `(X - 5) * (X^2 + 2*X + 2) * (X^2 + 5*X + 3) * (X^2 - 3*X - 3)` with all four factors
   irreducible and quadratics pairwise distinct.
3. `g7_5176_mod647_ramification`: over `ZMod 647`,
   `(X + 271) * (X + 197)^2 * (X - 303)^2 * (X - 30)^2` with four pairwise distinct roots
   (`1·2²·2²` ramification above $647$).
4. `g7_5176_D7_galois_cert`: summary theorem bundling the discriminant
   `2271970783657984 = 128^2 * 5176^3`, irreducibility mod 3, `[1, 2, 2, 2]` splits
   at 7 and 11, and `1·2²·2²` ramification at 647.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH5176D7GaloisCert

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

/-! ### 1. Mod-7 `[1, 2, 2, 2]` Factorization -/

theorem g7_5176_mod7_factorization :
    g7_5176.map (Int.castRingHom (ZMod 7)) =
      (X + 2) * (X ^ 2 + 2 * X - 2) * (X ^ 2 + 3 * X - 1) * (X ^ 2 - X - 3) ∧
    Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 - X - 3 : Polynomial (ZMod 7)) ∧
    (X + 2 : Polynomial (ZMod 7)).natDegree = 1 ∧
    (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 - X - 3 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 + 3 * X - 1 ∧
    (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3 ∧
    (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_,
    by compute_degree!, by compute_degree!, by compute_degree!, by compute_degree!,
    ?_, ?_, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 7) g7_5176
      ((X + 2) * (X ^ 2 + 2 * X - 2) * (X ^ 2 + 3 * X - 1) * (X ^ 2 - X - 3))
      (-X ^ 6 - 3 * X ^ 5 + 6 * X ^ 4 + 18 * X ^ 3 - X ^ 2 - 8 * X + 2)
      (by unfold g7_5176; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] using h
  · have heq : (X + 2 : Polynomial (ZMod 7)) = X - C (-2 : ZMod 7) := by
      rw [map_neg, sub_neg_eq_add]; rfl
    rw [heq]
    exact irreducible_X_sub_C (-2 : ZMod 7)
  · refine quad_irreducible_of_no_roots (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 - X - 3 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 7)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h0
    revert h0; decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 7)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 7)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h0
    revert h0; decide +revert

/-! ### 2. Mod-11 `[1, 2, 2, 2]` Factorization -/

theorem g7_5176_mod11_factorization :
    g7_5176.map (Int.castRingHom (ZMod 11)) =
      (X - 5) * (X ^ 2 + 2 * X + 2) * (X ^ 2 + 5 * X + 3) * (X ^ 2 - 3 * X - 3) ∧
    Irreducible (X - 5 : Polynomial (ZMod 11)) ∧
    Irreducible (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ∧
    Irreducible (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ∧
    Irreducible (X ^ 2 - 3 * X - 3 : Polynomial (ZMod 11)) ∧
    (X - 5 : Polynomial (ZMod 11)).natDegree = 1 ∧
    (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)).natDegree = 2 ∧
    (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)).natDegree = 2 ∧
    (X ^ 2 - 3 * X - 3 : Polynomial (ZMod 11)).natDegree = 2 ∧
    (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ≠ X ^ 2 + 5 * X + 3 ∧
    (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ≠ X ^ 2 - 3 * X - 3 ∧
    (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ≠ X ^ 2 - 3 * X - 3 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_,
    by compute_degree!, by compute_degree!, by compute_degree!, by compute_degree!,
    ?_, ?_, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 11) g7_5176
      ((X - 5) * (X ^ 2 + 2 * X + 2) * (X ^ 2 + 5 * X + 3) * (X ^ 2 - 3 * X - 3))
      (X ^ 5 + X ^ 4 - 8 * X ^ 3 - 32 * X ^ 2 - 30 * X - 8)
      (by unfold g7_5176; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat] using h
  · exact irreducible_X_sub_C (5 : ZMod 11)
  · refine quad_irreducible_of_no_roots (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 - 3 * X - 3 : Polynomial (ZMod 11))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 11)) h
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 11)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 11)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert

/-! ### 3. Mod-647 Ramification Factorization (`1 · 2² · 2²`) -/

theorem g7_5176_mod647_ramification :
    g7_5176.map (Int.castRingHom (ZMod 647)) =
      (X + 271) * (X + 197) ^ 2 * (X - 303) ^ 2 * (X - 30) ^ 2 ∧
    ((-271 : ZMod 647) ≠ -197 ∧ (-271 : ZMod 647) ≠ 303 ∧ (-271 : ZMod 647) ≠ 30 ∧
      (-197 : ZMod 647) ≠ 303 ∧ (-197 : ZMod 647) ≠ 30 ∧ (303 : ZMod 647) ≠ 30) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have h := map_zmod_eq_of_eq_add_mul (p := 647) g7_5176
    ((X + 271) * (X + 197) ^ 2 * (X - 303) ^ 2 * (X - 30) ^ 2)
    (260 * X ^ 5 + 10300 * X ^ 4 - 12121374 * X ^ 3 - 820782782 * X ^ 2 +
      79816827186 * X - 1343152203734)
    (by unfold g7_5176; ring)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_ofNat] using h

/-! ### 4. Summary $D_7$ Galois & Ramification Certificate -/

theorem g7_5176_D7_galois_cert :
    ((2271970783657984 : ℤ) = 128 ^ 2 * 5176 ^ 3 ∧ Nat.Prime 647) ∧
    Irreducible (g7_5176.map (Int.castRingHom (ZMod 3))) ∧
    (g7_5176.map (Int.castRingHom (ZMod 7)) =
        (X + 2) * (X ^ 2 + 2 * X - 2) * (X ^ 2 + 3 * X - 1) * (X ^ 2 - X - 3) ∧
      Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 - X - 3 : Polynomial (ZMod 7)) ∧
      (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 + 3 * X - 1 ∧
      (X ^ 2 + 2 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3 ∧
      (X ^ 2 + 3 * X - 1 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3) ∧
    (g7_5176.map (Int.castRingHom (ZMod 11)) =
        (X - 5) * (X ^ 2 + 2 * X + 2) * (X ^ 2 + 5 * X + 3) * (X ^ 2 - 3 * X - 3) ∧
      Irreducible (X - 5 : Polynomial (ZMod 11)) ∧
      Irreducible (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ∧
      Irreducible (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ∧
      Irreducible (X ^ 2 - 3 * X - 3 : Polynomial (ZMod 11)) ∧
      (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ≠ X ^ 2 + 5 * X + 3 ∧
      (X ^ 2 + 2 * X + 2 : Polynomial (ZMod 11)) ≠ X ^ 2 - 3 * X - 3 ∧
      (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ≠ X ^ 2 - 3 * X - 3) ∧
    (g7_5176.map (Int.castRingHom (ZMod 647)) =
        (X + 271) * (X + 197) ^ 2 * (X - 303) ^ 2 * (X - 30) ^ 2 ∧
      (-271 : ZMod 647) ≠ -197 ∧ (-271 : ZMod 647) ≠ 303 ∧ (-271 : ZMod 647) ≠ 30 ∧
      (-197 : ZMod 647) ≠ 303 ∧ (-197 : ZMod 647) ≠ 30 ∧ (303 : ZMod 647) ≠ 30) := by
  have ⟨_, _, hdisc⟩ := g7_5176_discriminant_value
  have hp647 : Nat.Prime 647 := H5176_p7_only_and_gz_witness.2.1
  have h7 := g7_5176_mod7_factorization
  have h11 := g7_5176_mod11_factorization
  have h647 := g7_5176_mod647_ramification
  exact ⟨⟨hdisc, hp647⟩,
    g7_5176_irreducible_mod_3,
    ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1,
      h7.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.1, h7.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1,
      h11.2.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.2.2⟩,
    h647⟩

end DarmonVonkH5176D7GaloisCert

end Bsd389a1
