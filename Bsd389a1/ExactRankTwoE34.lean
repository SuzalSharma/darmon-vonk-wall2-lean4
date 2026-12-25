import Bsd389a1.ExactRankOneCurves

/-!
# Exact Mordell-Weil Rank 2 for `E_34`

Using `two_pow_mwRank_mul_four_le`, `mwRank_34_ge_two`, and mod-16 local obstructions on
`alphaDualHom 34` ruling out classes `2` and `34`, this file proves:
- `mwRank_34_eq_two : mwRank 34 = 2`
-/

namespace Bsd389a1

open WeierstrassCurve

private lemma alphaHom_34_mem_Q_S_2 (P : (En (34 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (34 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 ({2, 17} : Finset ℕ) := by
  have hp17 : Nat.Prime 17 := by norm_num
  have hmem := alphaHom_mem_Q_S_2 (n := 34) (by norm_num) P
  intro p hp hpT
  apply hmem p hp
  intro hpS
  rw [supportPrimes, Nat.mem_primeFactors] at hpS
  have hdvd : p ∣ 2 ^ 2 * 17 := by simpa using hpS.2.1
  rcases hp.dvd_mul.mp hdvd with h2p | h17p
  · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)
    exact hpT (by subst hp2; simp)
  · have hp17' := (Nat.prime_dvd_prime_iff_eq hp hp17).mp h17p
    exact hpT (by subst hp17'; simp)

private lemma alphaDual_34_even_two (Q : (EnDual (34 : ℚ)).toAffine.Point) :
    Even (padicValRat 2 (alphaDual 34 Q)) := by
  by_contra h2
  have hp17 : Nat.Prime 17 := by norm_num
  have hv2_self : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' Nat.prime_two
  have hv17_self : padicValRat 17 (17 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' hp17
  have hnot34 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 34 * r0 ^ 2 → False := by
    intro r0 hr0_ne heq_1
    have hlt := congrArg (padicValRat 17) heq_1.symm
    have : Fact (Nat.Prime 17) := ⟨hp17⟩
    have hv17_2 : padicValRat 17 (2 : ℚ) = 0 := by
      simpa using padicValRat_int_zero_of_not_dvd' hp17 (m := 2) (by decide)
    rw [show (34 : ℚ) * r0 ^ 2 = 17 * (2 * r0 ^ 2) by ring,
        padicValRat.mul (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr0_ne)),
        padicValRat.mul two_ne_zero (pow_ne_zero 2 hr0_ne),
        hv17_self, hv17_2, padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt
    omega
  have hpos : 0 < alphaDual 34 Q := alphaDual_pos 34 (by norm_num) Q
  have heven_other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 →
      Even (padicValRat p (alphaDual 34 Q)) := by
    intro p hp hp2 hp17ne
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 34 := by
      intro hd
      have hdN : p ∣ 2 ^ 2 * 17 := by simpa using Int.natCast_dvd.mp hd
      rcases hp.dvd_mul.mp hdN with h2d | h17d
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d))
      · exact hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp h17d)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (34 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero]; simp
      · rw [alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 34 X Y).mp hns.1)
  let u : ℚˣ := Units.mk0 ((2 : ℚ)⁻¹ * alphaDual 34 Q)
    (mul_ne_zero (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 34 Q))
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr two_pos) hpos
  have hu_even_not17 : ∀ p : ℕ, p.Prime → p ≠ 17 → Even (padicValRat p (u : ℚ)) := by
    intro p hp hp17ne
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((2 : ℚ)⁻¹ * alphaDual 34 Q))
    rw [padicValRat.mul (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 34 Q), padicValRat.inv]
    by_cases hp2 : p = 2
    · subst hp2
      rw [hv2_self]
      rw [Int.not_even_iff_odd] at h2
      obtain ⟨k, hk⟩ := h2
      exact ⟨k, by omega⟩
    · have hv2 : padicValRat p (2 : ℚ) = 0 :=
        padicValRat_int_zero_of_not_dvd' hp fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd.mp hd))
      rw [hv2, neg_zero, zero_add]
      exact heven_other p hp hp2 hp17ne
  by_cases h17 : Even (padicValRat 17 (u : ℚ))
  · have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := fun p hp => by
      by_cases hp17ne : p = 17
      · subst hp17ne; exact h17
      · exact hu_even_not17 p hp hp17ne
    obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
    have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
    have ha_eq : alphaDual 34 Q = 2 * r ^ 2 := by
      have hu_eq : (2 : ℚ)⁻¹ * alphaDual 34 Q = r * r := hr
      linarith
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (34 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 34) (d := 2) (c := 2312)
            (by norm_num) (by norm_num) (fun k hk => Int.Prime.dvd_pow' Nat.prime_two hk)
            hX ((EnDual_equation_iff 34 X Y).mp hns.1) hr0 ha_eq
        exact no_primitive_sol_mod16 rfl rfl hcop heq
  · let w : ℚˣ := Units.mk0 ((17 : ℚ)⁻¹ * (u : ℚ))
      (mul_ne_zero (inv_ne_zero (by norm_num)) u.ne_zero)
    have hw_pos : 0 < (w : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hu_pos
    have hw_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (w : ℚ)) := by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      change Even (padicValRat p ((17 : ℚ)⁻¹ * (u : ℚ)))
      rw [padicValRat.mul (inv_ne_zero (by norm_num)) u.ne_zero, padicValRat.inv]
      by_cases hp17ne : p = 17
      · subst hp17ne
        rw [hv17_self]
        rw [Int.not_even_iff_odd] at h17
        obtain ⟨k, hk⟩ := h17
        exact ⟨k, by omega⟩
      · have hv17 : padicValRat p (17 : ℚ) = 0 :=
          padicValRat_int_zero_of_not_dvd' hp fun hd =>
            hp17ne ((Nat.prime_dvd_prime_iff_eq hp hp17).mp (Int.natCast_dvd.mp hd))
        rw [hv17, neg_zero, zero_add]
        exact hu_even_not17 p hp hp17ne
    obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hw_pos.le, hw_all⟩
    have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact w.ne_zero hr
    have ha_eq : alphaDual 34 Q = 34 * r ^ 2 := by
      have hw_eq : (17 : ℚ)⁻¹ * ((2 : ℚ)⁻¹ * alphaDual 34 Q) = r * r := hr
      linarith
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (34 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot34 r hr0 ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact hnot34 r hr0 ha_eq
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 34) (d := 34) (c := 136)
            (by norm_num) (by norm_num)
            (fun k hk => int_dvd_mul_of_sq Nat.prime_two hp17 (by norm_num) hk)
            hX ((EnDual_equation_iff 34 X Y).mp hns.1) hr0 ha_eq
        exact no_primitive_sol_mod16 rfl rfl hcop heq

private lemma alphaDualHom_34_mem_Q_S_2 (Q : (EnDual (34 : ℚ)).toAffine.Point) :
    (alphaDualHom (by norm_num : (34 : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 {17} := by
  intro p hp hp17
  rw [Finset.mem_singleton] at hp17
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  by_cases hp2 : p = 2
  · subst hp2; exact alphaDual_34_even_two Q
  · have hp17_prime : Nat.Prime 17 := by norm_num
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 34 := by
      intro hd
      have hdN : p ∣ 2 ^ 2 * 17 := by simpa using Int.natCast_dvd.mp hd
      rcases hp.dvd_mul.mp hdN with h2 | h17
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact hp17 ((Nat.prime_dvd_prime_iff_eq hp hp17_prime).mp h17)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (34 : ℚ)).toAffine.Point) = 0 from rfl,
          Units.val_mk0, alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [Units.val_mk0, alphaDual_some_zero]; simp
      · rw [Units.val_mk0, alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 34 X Y).mp hns.1)

/-- Exact Mordell-Weil rank of `E_34 : y^2 = x^3 - 1156 x` is `2`. -/
theorem mwRank_34_eq_two : mwRank 34 = 2 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (34 : ℚ) ≠ 0))) ≤ 8 := by
    have hcard : ({2, 17} : Finset ℕ).card = 2 := by decide
    have hle := card_range_alphaHom_le (n := 34) (by norm_num) {2, 17} alphaHom_34_mem_Q_S_2
    rw [hcard] at hle
    exact hle
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (34 : ℚ) ≠ 0))) ≤ 2 := by
    simpa using card_range_alphaDualHom_pos_le (n := 34) (by norm_num) {17}
      alphaDualHom_34_mem_Q_S_2
  have hbound : 4 * 2 ^ mwRank 34 ≤ 16 := by
    calc 4 * 2 ^ mwRank 34
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (34 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (34 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 34 (by norm_num)
      _ ≤ 8 * 2 := Nat.mul_le_mul h1 h2
      _ = 16 := by norm_num
  have hle : mwRank 34 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ mwRank 34 := by omega
    have h8 : 8 ≤ 2 ^ mwRank 34 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ mwRank 34 := Nat.pow_le_pow_right (by norm_num) hge3
    omega
  exact Nat.le_antisymm hle mwRank_34_ge_two

end Bsd389a1
