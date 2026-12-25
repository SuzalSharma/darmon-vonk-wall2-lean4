import Bsd389a1.DarmonVonkH817MonogenicQuintic

/-!
# Dihedral $D_5$ Galois & Ramification Certificates for $H_{817}^+$

Formalizes explicit Frobenius and ramification factorization certificates for the
monogenic-unit quintic generator
  `g5_817_int(X) := X^5 + X^4 - 6*X^3 - 5*X^2 + 3*X + 1`
of $H_{817}^+$ ($D_2 = 817 = 19 \cdot 43$, $\mathrm{Gal} \cong D_5$):

1. `g5_817_mod5_factorization`: `[1, 2, 2]` split over `ZMod 5`
   `(X - 1) * (X^2 + 3) * (X^2 + 2*X + 3)` with all three factors irreducible and distinct
   (inertia reflection witness for $817 \equiv 2 \pmod{5}$).
2. `g5_817_mod7_factorization`: `[1, 2, 2]` split over `ZMod 7`
   `(X + 2) * (X^2 + 2*X + 3) * (X^2 + 4*X + 6)` with all three factors irreducible and distinct.
3. `g5_817_mod19_ramification`: `(X + 9) * (X + 4)^2 * (X - 8)^2` over `ZMod 19`
   with pairwise distinct roots (`1·2²` ramification above $19$).
4. `g5_817_mod43_ramification`: `(X - 8) * (X + 12)^2 * (X + 14)^2` over `ZMod 43`
   with pairwise distinct roots (`1·2²` ramification above $43$).
5. `g5_817_D5_galois_cert`: summary theorem bundling the square discriminant `667489 = 817^2`,
   irreducibility mod 2, `[1, 2, 2]` splits at 5 and 7, and `1·2²` ramification at 19 and 43.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH817D5GaloisCert

private lemma map_zmod_eq_of_eq_add_mul {p : ℕ} (f g q : Polynomial ℤ)
    (h : f = g + (p : Polynomial ℤ) * q) :
    f.map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)) := by
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast,
    ZMod.natCast_self] using hm

private lemma quad_irreducible_of_no_roots' {F : Type*} [Field F]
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

/-! ### 1. Mod-5 `[1, 2, 2]` Factorization (Inertia Reflection Witness for `817 ≡ 2 mod 5`) -/

theorem g5_817_mod5_factorization :
    g5_817_int.map (Int.castRingHom (ZMod 5)) =
      (X - 1) * (X ^ 2 + 3) * (X ^ 2 + 2 * X + 3) ∧
    Irreducible (X - 1 : Polynomial (ZMod 5)) ∧
    Irreducible (X ^ 2 + 3 : Polynomial (ZMod 5)) ∧
    Irreducible (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 5)) ∧
    (X - 1 : Polynomial (ZMod 5)).natDegree = 1 ∧
    (X ^ 2 + 3 : Polynomial (ZMod 5)).natDegree = 2 ∧
    (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 5)).natDegree = 2 ∧
    (X ^ 2 + 3 : Polynomial (ZMod 5)) ≠ X ^ 2 + 2 * X + 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, by compute_degree!, by compute_degree!, by compute_degree!, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 5) g5_817_int
      ((X - 1) * (X ^ 2 + 3) * (X ^ 2 + 2 * X + 3))
      (-2 * X ^ 3 - X ^ 2 + 2)
      (by unfold g5_817_int; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] using h
  · simpa using (irreducible_X_sub_C (1 : ZMod 5))
  · refine quad_irreducible_of_no_roots' (X ^ 2 + 3 : Polynomial (ZMod 5))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots' (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 5))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h1 := congrArg (eval (1 : ZMod 5)) h
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h1
    revert h1; decide +revert

/-! ### 2. Mod-7 `[1, 2, 2]` Factorization -/

theorem g5_817_mod7_factorization :
    g5_817_int.map (Int.castRingHom (ZMod 7)) =
      (X + 2) * (X ^ 2 + 2 * X + 3) * (X ^ 2 + 4 * X + 6) ∧
    Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 + 4 * X + 6 : Polynomial (ZMod 7)) ∧
    (X + 2 : Polynomial (ZMod 7)).natDegree = 1 ∧
    (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 + 4 * X + 6 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7)) ≠ X ^ 2 + 4 * X + 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, by compute_degree!, by compute_degree!, by compute_degree!, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 7) g5_817_int
      ((X + 2) * (X ^ 2 + 2 * X + 3) * (X ^ 2 + 4 * X + 6))
      (-X ^ 4 - 5 * X ^ 3 - 9 * X ^ 2 - 9 * X - 5)
      (by unfold g5_817_int; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat] using h
  · have heq : (X + 2 : Polynomial (ZMod 7)) = X - C (-2 : ZMod 7) := by
      rw [map_neg, sub_neg_eq_add]
      rfl
    rw [heq]
    exact irreducible_X_sub_C (-2 : ZMod 7)
  · refine quad_irreducible_of_no_roots' (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots' (X ^ 2 + 4 * X + 6 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h1 := congrArg (eval (1 : ZMod 7)) h
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at h1
    revert h1; decide +revert

/-! ### 3. Ramification Factorizations mod 19 and mod 43 (`1 · 2²`) -/

theorem g5_817_mod19_ramification :
    g5_817_int.map (Int.castRingHom (ZMod 19)) =
      (X + 9) * (X + 4) ^ 2 * (X - 8) ^ 2 ∧
    ((-9 : ZMod 19) ≠ -4 ∧ (-9 : ZMod 19) ≠ 8 ∧ (-4 : ZMod 19) ≠ 8) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h := map_zmod_eq_of_eq_add_mul (p := 19) g5_817_int
    ((X + 9) * (X + 4) ^ 2 * (X - 8) ^ 2)
    (6 * X ^ 3 + 9 * X ^ 2 - 175 * X - 485)
    (by unfold g5_817_int; ring)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_ofNat] using h

theorem g5_817_mod43_ramification :
    g5_817_int.map (Int.castRingHom (ZMod 43)) =
      (X - 8) * (X + 12) ^ 2 * (X + 14) ^ 2 ∧
    ((8 : ZMod 43) ≠ -12 ∧ (8 : ZMod 43) ≠ -14 ∧ (-12 : ZMod 43) ≠ -14) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h := map_zmod_eq_of_eq_add_mul (p := 43) g5_817_int
    ((X - 8) * (X + 12) ^ 2 * (X + 14) ^ 2)
    (-X ^ 4 - 14 * X ^ 3 - 15 * X ^ 2 + 969 * X + 5251)
    (by unfold g5_817_int; ring)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_ofNat] using h

/-! ### 4. Summary $D_5$ Galois & Ramification Certificate -/

theorem g5_817_D5_galois_cert :
    ((667489 : ℤ) = 817 ^ 2 ∧ (667489 : ℤ) = 19 ^ 2 * 43 ^ 2 ∧
      Nat.Prime 19 ∧ Nat.Prime 43) ∧
    Irreducible (g5_817_int.map (Int.castRingHom (ZMod 2))) ∧
    (g5_817_int.map (Int.castRingHom (ZMod 5)) =
        (X - 1) * (X ^ 2 + 3) * (X ^ 2 + 2 * X + 3) ∧
      Irreducible (X - 1 : Polynomial (ZMod 5)) ∧
      Irreducible (X ^ 2 + 3 : Polynomial (ZMod 5)) ∧
      Irreducible (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 5))) ∧
    (g5_817_int.map (Int.castRingHom (ZMod 7)) =
        (X + 2) * (X ^ 2 + 2 * X + 3) * (X ^ 2 + 4 * X + 6) ∧
      Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 + 2 * X + 3 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 + 4 * X + 6 : Polynomial (ZMod 7))) ∧
    (g5_817_int.map (Int.castRingHom (ZMod 19)) =
        (X + 9) * (X + 4) ^ 2 * (X - 8) ^ 2 ∧
      (-9 : ZMod 19) ≠ -4 ∧ (-9 : ZMod 19) ≠ 8 ∧ (-4 : ZMod 19) ≠ 8) ∧
    (g5_817_int.map (Int.castRingHom (ZMod 43)) =
        (X - 8) * (X + 12) ^ 2 * (X + 14) ^ 2 ∧
      (8 : ZMod 43) ≠ -12 ∧ (8 : ZMod 43) ≠ -14 ∧ (-12 : ZMod 43) ≠ -14) := by
  have ⟨_, _, hsq, hfac, hp19, hp43⟩ := g5_817_discriminant
  have h5 := g5_817_mod5_factorization
  have h7 := g5_817_mod7_factorization
  have h19 := g5_817_mod19_ramification
  have h43 := g5_817_mod43_ramification
  exact ⟨⟨hsq, hfac, hp19, hp43⟩,
    g5_817_irreducible_mod_2.2,
    ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1⟩,
    ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1⟩,
    ⟨h19.1, h19.2.1, h19.2.2.1, h19.2.2.2⟩,
    ⟨h43.1, h43.2.1, h43.2.2.1, h43.2.2.2⟩⟩

end DarmonVonkH817D5GaloisCert

end Bsd389a1
