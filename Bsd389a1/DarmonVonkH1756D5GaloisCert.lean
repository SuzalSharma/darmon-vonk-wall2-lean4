import Bsd389a1.DarmonVonkH1756P7OnlyQuintic

/-!
# Dihedral $D_5$ Galois & Ramification Certificates for $H_{1756}^+$

Formalizes explicit Frobenius and ramification factorization certificates for the
$p = 7$-only cyclic quintic generator
  `g5_1756(X) := X^5 - 2*X^4 - 10*X^3 + 14*X^2 + 21*X - 16`
of $H_{1756}^+$ ($D = 1756 = 4 \cdot 439$, $\mathrm{Gal} \cong D_5$):

1. `g5_1756_mod7_factorization`: `[1, 2, 2]` split over `ZMod 7`
   `(X + 2) * (X^2 - 3*X - 2) * (X^2 - X - 3)` with all three factors irreducible and distinct.
2. `g5_1756_mod11_factorization`: `[1, 2, 2]` split over `ZMod 11`
   `(X + 3) * (X^2 + X - 3) * (X^2 + 5*X + 3)` with all three factors irreducible and distinct.
3. `g5_1756_mod439_ramification`: `(X - 80) * (X + 89)^2 * (X - 50)^2` over `ZMod 439`
   with pairwise distinct roots (`1·2²` ramification above $439$).
4. `g5_1756_D5_galois_cert`: summary theorem bundling the discriminant
   `197346304 = 8^2 * 1756^2 = 2^10 * 439^2`, irreducibility mod 3, `[1, 2, 2]` splits
   at 7 and 11, and `1·2²` ramification at 439.
-/

namespace Bsd389a1

open Polynomial

section DarmonVonkH1756D5GaloisCert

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

/-! ### 1. Mod-7 `[1, 2, 2]` Factorization -/

theorem g5_1756_mod7_factorization :
    g5_1756.map (Int.castRingHom (ZMod 7)) =
      (X + 2) * (X ^ 2 - 3 * X - 2) * (X ^ 2 - X - 3) ∧
    Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7)) ∧
    Irreducible (X ^ 2 - X - 3 : Polynomial (ZMod 7)) ∧
    (X + 2 : Polynomial (ZMod 7)).natDegree = 1 ∧
    (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 - X - 3 : Polynomial (ZMod 7)).natDegree = 2 ∧
    (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, by compute_degree!, by compute_degree!, by compute_degree!, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 7) g5_1756
      ((X + 2) * (X ^ 2 - 3 * X - 2) * (X ^ 2 - X - 3))
      (X ^ 2 - X - 4)
      (by unfold g5_1756; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat] using h
  · have heq : (X + 2 : Polynomial (ZMod 7)) = X - C (-2 : ZMod 7) := by
      rw [map_neg, sub_neg_eq_add]; rfl
    rw [heq]
    exact irreducible_X_sub_C (-2 : ZMod 7)
  · refine quad_irreducible_of_no_roots (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 - X - 3 : Polynomial (ZMod 7))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 7)) h
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert

/-! ### 2. Mod-11 `[1, 2, 2]` Factorization -/

theorem g5_1756_mod11_factorization :
    g5_1756.map (Int.castRingHom (ZMod 11)) =
      (X + 3) * (X ^ 2 + X - 3) * (X ^ 2 + 5 * X + 3) ∧
    Irreducible (X + 3 : Polynomial (ZMod 11)) ∧
    Irreducible (X ^ 2 + X - 3 : Polynomial (ZMod 11)) ∧
    Irreducible (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ∧
    (X + 3 : Polynomial (ZMod 11)).natDegree = 1 ∧
    (X ^ 2 + X - 3 : Polynomial (ZMod 11)).natDegree = 2 ∧
    (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)).natDegree = 2 ∧
    (X ^ 2 + X - 3 : Polynomial (ZMod 11)) ≠ X ^ 2 + 5 * X + 3 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, by compute_degree!, by compute_degree!, by compute_degree!, ?_⟩
  · have h := map_zmod_eq_of_eq_add_mul (p := 11) g5_1756
      ((X + 3) * (X ^ 2 + X - 3) * (X ^ 2 + 5 * X + 3))
      (-X ^ 4 - 3 * X ^ 3 + X ^ 2 + 6 * X + 1)
      (by unfold g5_1756; ring)
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat] using h
  · have heq : (X + 3 : Polynomial (ZMod 11)) = X - C (-3 : ZMod 11) := by
      rw [map_neg, sub_neg_eq_add]; rfl
    rw [heq]
    exact irreducible_X_sub_C (-3 : ZMod 11)
  · refine quad_irreducible_of_no_roots (X ^ 2 + X - 3 : Polynomial (ZMod 11))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · refine quad_irreducible_of_no_roots (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11))
      (by compute_degree!) (fun a => ?_)
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases a <;> decide +revert
  · intro h
    have h0 := congrArg (eval (0 : ZMod 11)) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h0
    revert h0; decide +revert

/-! ### 3. Mod-439 Ramification Factorization (`1 · 2²`) -/

theorem g5_1756_mod439_ramification :
    g5_1756.map (Int.castRingHom (ZMod 439)) =
      (X - 80) * (X + 89) ^ 2 * (X - 50) ^ 2 ∧
    ((80 : ZMod 439) ≠ -89 ∧ (80 : ZMod 439) ≠ 50 ∧ (-89 : ZMod 439) ≠ 50) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h := map_zmod_eq_of_eq_add_mul (p := 439) g5_1756
    ((X - 80) * (X + 89) ^ 2 * (X - 50) ^ 2)
    (31 * X ^ 3 - 554 * X ^ 2 - 108361 * X + 3608656)
    (by unfold g5_1756; ring)
  simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_ofNat] using h

/-! ### 4. Summary $D_5$ Galois & Ramification Certificate -/

theorem g5_1756_D5_galois_cert :
    ((197346304 : ℤ) = 8 ^ 2 * 1756 ^ 2 ∧ (197346304 : ℤ) = 2 ^ 10 * 439 ^ 2 ∧
      Nat.Prime 439) ∧
    Irreducible (g5_1756.map (Int.castRingHom (ZMod 3))) ∧
    (g5_1756.map (Int.castRingHom (ZMod 7)) =
        (X + 2) * (X ^ 2 - 3 * X - 2) * (X ^ 2 - X - 3) ∧
      Irreducible (X + 2 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7)) ∧
      Irreducible (X ^ 2 - X - 3 : Polynomial (ZMod 7)) ∧
      (X ^ 2 - 3 * X - 2 : Polynomial (ZMod 7)) ≠ X ^ 2 - X - 3) ∧
    (g5_1756.map (Int.castRingHom (ZMod 11)) =
        (X + 3) * (X ^ 2 + X - 3) * (X ^ 2 + 5 * X + 3) ∧
      Irreducible (X + 3 : Polynomial (ZMod 11)) ∧
      Irreducible (X ^ 2 + X - 3 : Polynomial (ZMod 11)) ∧
      Irreducible (X ^ 2 + 5 * X + 3 : Polynomial (ZMod 11)) ∧
      (X ^ 2 + X - 3 : Polynomial (ZMod 11)) ≠ X ^ 2 + 5 * X + 3) ∧
    (g5_1756.map (Int.castRingHom (ZMod 439)) =
        (X - 80) * (X + 89) ^ 2 * (X - 50) ^ 2 ∧
      (80 : ZMod 439) ≠ -89 ∧ (80 : ZMod 439) ≠ 50 ∧ (-89 : ZMod 439) ≠ 50) := by
  have ⟨_, _, hdisc1, hdisc2, hp439⟩ := g5_1756_discriminant
  have h7 := g5_1756_mod7_factorization
  have h11 := g5_1756_mod11_factorization
  have h439 := g5_1756_mod439_ramification
  exact ⟨⟨hdisc1, hdisc2, hp439⟩,
    g5_1756_irreducible_mod_3,
    ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.2.2.2⟩,
    ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.2.2.2⟩,
    ⟨h439.1, h439.2.1, h439.2.2.1, h439.2.2.2⟩⟩

end DarmonVonkH1756D5GaloisCert

end Bsd389a1
