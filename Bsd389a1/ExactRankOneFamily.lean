import Bsd389a1.ExactRankThreeE1254

/-!
# Exact Mordell-Weil Rank 1 and Congruent Numbers for `E_7` and `E_14`

Formalizes the congruent number curves `E_7` and `E_14` with integral non-torsion generators:
- `E7_P1 = (25, 120)` on `E_7 : y^2 = x^3 - 49 x`
- `E14_P1 = (18, 48)` on `E_14 : y^2 = x^3 - 196 x`

Using `no_primitive_sol_dual_of_prime_mod_four_eq_three` at `q = 7 ≡ 3 (mod 4)` (and
`no_primitive_sol_mod16` for `E_14`), proves:
- `mwRank_7_eq_one : mwRank 7 = 1`
- `mwRank_14_eq_one : mwRank 14 = 1`
- `isCongruentNumber_7 : IsCongruentNumber 7`
- `isCongruentNumber_14 : IsCongruentNumber 14`
-/

namespace Bsd389a1

open WeierstrassCurve

section RankOneE7

noncomputable def E7_P1 : (En (7 : ℚ)).toAffine.Point :=
  .some 25 120 (En_nonsingular_of_eq (by norm_num) (by norm_num))

private lemma sqEquiv_symm_e7 {a b : ℚ} (h : SqEquiv a b) : SqEquiv b a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by field_simp [hc]⟩

/-- `E7_P1 = (25, 120)` has infinite order on `E_7(ℚ)`. -/
theorem E7_P1_linearIndependent : LinearIndependent ℤ ![E7_P1] := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  refine linearIndependent_of_deltaHom_descent (n := 7) (by norm_num) ![E7_P1] fun e he01 he_ne => ?_
  have he0 : e 0 = 1 := by
    rcases he01 0 with h0 | h1
    · exfalso; apply he_ne; ext i; fin_cases i; exact h0
    · exact h1
  have hQ : (∑ i : Fin 1, e i • (![E7_P1] i)) = E7_P1 := by simp [he0]
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hb : betaHom (n := 7) (by norm_num) E7_P1 = 0 := congrArg Prod.snd heq
    have hsq := (betaHom_eq_zero_iff (n := 7) (by norm_num) E7_P1).mp hb
    simp only [E7_P1, beta_some_ne_n (by norm_num : (25 : ℚ) ≠ 7)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 3) (p := 2) (c := 1)
      hp2 (by decide) (by norm_num) (by norm_num) hsq
  · intro heq
    have ha : alphaHom (n := 7) (by norm_num) E7_P1 =
        alphaHom (n := 7) (by norm_num)
          (.some 0 0 (En_nonsingular_of_eq (n := 7) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 7) (by norm_num) E7_P1 _).mp ha
    simp only [E7_P1, alpha_some_ne_zero (by norm_num : (25 : ℚ) ≠ 0), alpha_some_zero] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_e7 hsq)
  · intro heq
    have ha : alphaHom (n := 7) (by norm_num) E7_P1 =
        alphaHom (n := 7) (by norm_num)
          (.some 7 0 (En_nonsingular_of_eq (n := 7) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 7) (by norm_num) E7_P1 _).mp ha
    simp only [E7_P1, alpha_some_ne_zero (by norm_num : (25 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (7 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 5) (p := 7) (c := 1)
      hp7 (by decide) (by norm_num) (by norm_num) (sqEquiv_symm_e7 hsq)
  · intro heq
    have ha : alphaHom (n := 7) (by norm_num) E7_P1 =
        alphaHom (n := 7) (by norm_num)
          (.some (-7) 0 (En_nonsingular_of_eq (n := 7) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 7) (by norm_num) E7_P1 _).mp ha
    simp only [E7_P1, alpha_some_ne_zero (by norm_num : (25 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (-7 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_e7 hsq)

/-- `7` is a congruent number. -/
theorem isCongruentNumber_7 : IsCongruentNumber 7 := by
  rw [congruent_iff_exists_non_two_torsion 7 (by norm_num)]
  refine ⟨E7_P1, fun h2 => ?_⟩
  have h00 := (Fintype.linearIndependent_iff.mp E7_P1_linearIndependent) ![2] (by
    simpa [Fin.sum_univ_one, two_zsmul] using h2) 0
  norm_num at h00

private lemma alphaHom_7_mem_Q_S_2 (P : (En (7 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (7 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 {7} := by
  have hp7 : Nat.Prime 7 := by norm_num
  intro p hp hp7_ne
  rw [Finset.mem_singleton] at hp7_ne
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (7 : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alpha_zero]; simp
  · by_cases hx : x = 0
    · subst hx; rw [Units.val_mk0, alpha_some_zero]; simp
    · rw [Units.val_mk0, alpha_some_ne_zero hx]
      have hp_ndvd : ¬ (p : ℤ) ∣ 7 := fun hd =>
        hp7_ne ((Nat.prime_dvd_prime_iff_eq hp hp7).mp (Int.natCast_dvd.mp hd))
      exact even_padicValRat_of_En_not_dvd (by norm_num) hp hp_ndvd hx
        ((En_equation_iff 7 x y).mp hns.1)

private lemma alphaDualHom_7_mem_Q_S_2 (Q : (EnDual (7 : ℚ)).toAffine.Point) :
    (alphaDualHom (by norm_num : (7 : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 {2} := by
  have hp7 : Nat.Prime 7 := by norm_num
  let S : Finset ℕ := {2, 7}
  have hS : ∀ p ∈ S, p.Prime := fun p hp => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact Nat.prime_two; exact hp7]
  have hsupp : ∀ Q' : (EnDual (7 : ℚ)).toAffine.Point, ∀ p : ℕ, p.Prime → p ∉ S →
      Even (padicValRat p (alphaDual 7 Q')) := by
    intro Q' p hp hpS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 7) (by norm_num) Q'
    have hp_sup : p ∉ supportPrimes 7 := by
      intro hs
      apply hpS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : p ∣ 2 * 7 := by simpa using hs.2.1
      rcases hp.dvd_mul.mp hdvd with h2d | h7d
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d]; simp [S]
    have hpar := hmem p hp hp_sup
    change padicParity p (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hp, Units.val_mk0] at hpar
  have h7_even : Even (padicValRat 7 (alphaDual 7 Q)) := by
    by_contra h7_odd
    obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 7) (by norm_num) S hS hsupp Q
    let d : ℕ := oddSupportProd S (alphaDual 7 Q)
    have hd_pos : 0 < d := oddSupportProd_pos hS _
    have h7_dvd_d : 7 ∣ d := (prime_dvd_oddSupportProd_iff hS _ hp7).mpr ⟨by simp [S], h7_odd⟩
    have hd_dvd_14 : d ∣ 14 := by simpa [S] using oddSupportProd_dvd_prod S (alphaDual 7 Q)
    have h7_not1 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = (d : ℚ) * r0 ^ 2 → False := by
      intro r0 hr0_ne h1
      have hlt := congrArg (padicValRat 7) h1
      have : Fact (Nat.Prime 7) := ⟨hp7⟩
      obtain ⟨m, hm_eq⟩ := h7_dvd_d
      have h7_ndvd_m : ¬ (7 : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have hmN : 7 ∣ m := Int.natCast_dvd.mp hmZ
        have h49 : 7 ^ 2 ∣ 14 := dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left 7 hmN) hd_dvd_14
        norm_num at h49
      have hm_pos : 0 < m := by
        by_contra hm0; have : m = 0 := by omega
        rw [this, mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hv7 : padicValRat 7 (7 : ℚ) = 1 := by simpa using padicValRat_prime_self' hp7
      have hvm : padicValRat 7 (m : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hp7 h7_ndvd_m
      rw [show (d : ℚ) * r0 ^ 2 = (7 : ℚ) * ((m : ℚ) * r0 ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by norm_num) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0_ne)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0_ne),
          hv7, hvm, padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt; omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (7 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact h7_not1 r hr0 ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact h7_not1 r hr0 ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 7 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_14 (show 14 ∣ 4 * 7 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * 7 ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 7) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        have h7d : (7 : ℤ) ∣ (d : ℤ) := by exact_mod_cast h7_dvd_d
        have hp7Z : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp hp7
        have h7c : (7 : ℤ) ∣ (cN : ℤ) := by
          obtain ⟨d₀, hd₀⟩ := h7d
          have h7_ndvd_d0 : ¬ (7 : ℤ) ∣ d₀ := by
            intro hd0
            have h49 : (49 : ℤ) ∣ (d : ℤ) := by
              rw [hd₀]; exact dvd_trans ⟨1, by ring⟩ (mul_dvd_mul_left 7 hd0)
            exact absurd (Int.natCast_dvd.mp h49) (fun h => absurd (dvd_trans h hd_dvd_14) (by norm_num))
          have hdiv : (7 : ℤ) ∣ d₀ * (cN : ℤ) := by
            refine ⟨4, ?_⟩
            apply mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0)
            calc (7 : ℤ) * (d₀ * (cN : ℤ)) = (7 * d₀) * (cN : ℤ) := by ring
              _ = (d : ℤ) * (cN : ℤ) := by rw [← hd₀]
              _ = 4 * 7 ^ 2 := hdc
              _ = 7 * (7 * 4) := by ring
          exact (hp7Z.dvd_or_dvd hdiv).resolve_left h7_ndvd_d0
        exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp7 (by decide)
          (by norm_num) (by norm_num) h7d h7c hdc hcop heq
  intro p hp hp2
  rw [Finset.mem_singleton] at hp2
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp, Units.val_mk0]
  by_cases hp7ne : p = 7
  · subst hp7ne; exact h7_even
  · exact hsupp Q p hp (by simp [S, hp2, hp7ne])

/-- Exact Mordell-Weil rank of `E_7 : y^2 = x^3 - 49 x` is `1`. -/
theorem mwRank_7_eq_one : mwRank 7 = 1 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (7 : ℚ) ≠ 0))) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := 7) (by norm_num) {7} alphaHom_7_mem_Q_S_2
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (7 : ℚ) ≠ 0))) ≤ 2 := by
    simpa using card_range_alphaDualHom_pos_le (n := 7) (by norm_num) {2} alphaDualHom_7_mem_Q_S_2
  have hbound : 4 * 2 ^ mwRank 7 ≤ 8 := by
    calc 4 * 2 ^ mwRank 7
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (7 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (7 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 7 (by norm_num)
      _ ≤ 4 * 2 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hle : mwRank 7 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ mwRank 7 := by omega
    have h4 : 4 ≤ 2 ^ mwRank 7 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ mwRank 7 := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  have hge : 1 ≤ mwRank 7 :=
    mwRank_ge_of_linearIndependent (n := 7) (by norm_num) ![E7_P1] E7_P1_linearIndependent
  exact Nat.le_antisymm hle hge

end RankOneE7

section RankOneE14

noncomputable def E14_P1 : (En (14 : ℚ)).toAffine.Point :=
  .some 18 48 (En_nonsingular_of_eq (by norm_num) (by norm_num))

private lemma sqEquiv_symm_e14 {a b : ℚ} (h : SqEquiv a b) : SqEquiv b a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by field_simp [hc]⟩

/-- `E14_P1 = (18, 48)` has infinite order on `E_14(ℚ)`. -/
theorem E14_P1_linearIndependent : LinearIndependent ℤ ![E14_P1] := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  refine linearIndependent_of_deltaHom_descent (n := 14) (by norm_num) ![E14_P1] fun e he01 he_ne => ?_
  have he0 : e 0 = 1 := by
    rcases he01 0 with h0 | h1
    · exfalso; apply he_ne; ext i; fin_cases i; exact h0
    · exact h1
  have hQ : (∑ i : Fin 1, e i • (![E14_P1] i)) = E14_P1 := by simp [he0]
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have ha : alphaHom (n := 14) (by norm_num) E14_P1 = 0 := congrArg Prod.fst heq
    have hsq := (alphaHom_eq_zero_iff (n := 14) (by norm_num) E14_P1).mp ha
    simp only [E14_P1, alpha_some_ne_zero (by norm_num : (18 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 3) (p := 2) (c := 1)
      hp2 (by decide) (by norm_num) (by norm_num) hsq
  · intro heq
    have ha : alphaHom (n := 14) (by norm_num) E14_P1 =
        alphaHom (n := 14) (by norm_num)
          (.some 0 0 (En_nonsingular_of_eq (n := 14) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 14) (by norm_num) E14_P1 _).mp ha
    simp only [E14_P1, alpha_some_ne_zero (by norm_num : (18 : ℚ) ≠ 0), alpha_some_zero] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_e14 hsq)
  · intro heq
    have ha : alphaHom (n := 14) (by norm_num) E14_P1 =
        alphaHom (n := 14) (by norm_num)
          (.some 14 0 (En_nonsingular_of_eq (n := 14) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 14) (by norm_num) E14_P1 _).mp ha
    simp only [E14_P1, alpha_some_ne_zero (by norm_num : (18 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (14 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 6) (p := 7) (c := 1)
      hp7 (by decide) (by norm_num) (by norm_num) (sqEquiv_symm_e14 hsq)
  · intro heq
    have ha : alphaHom (n := 14) (by norm_num) E14_P1 =
        alphaHom (n := 14) (by norm_num)
          (.some (-14) 0 (En_nonsingular_of_eq (n := 14) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (n := 14) (by norm_num) E14_P1 _).mp ha
    simp only [E14_P1, alpha_some_ne_zero (by norm_num : (18 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (-14 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) (sqEquiv_symm_e14 hsq)

/-- `14` is a congruent number. -/
theorem isCongruentNumber_14 : IsCongruentNumber 14 := by
  rw [congruent_iff_exists_non_two_torsion 14 (by norm_num)]
  refine ⟨E14_P1, fun h2 => ?_⟩
  have h00 := (Fintype.linearIndependent_iff.mp E14_P1_linearIndependent) ![2] (by
    simpa [Fin.sum_univ_one, two_zsmul] using h2) 0
  norm_num at h00

private lemma alphaHom_14_mem_Q_S_2 (P : (En (14 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (14 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 ({2, 7} : Finset ℕ) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hmem := alphaHom_mem_Q_S_2 (n := 14) (by norm_num) P
  intro p hp hpT
  apply hmem p hp
  intro hpS
  rw [supportPrimes, Nat.mem_primeFactors] at hpS
  have hdvd : p ∣ 2 ^ 2 * 7 := by simpa using hpS.2.1
  rcases hp.dvd_mul.mp hdvd with h2p | h7p
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)] at hpT
    exact hpT (by simp)
  · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp h7p] at hpT
    exact hpT (by simp)

private lemma alphaDualHom_14_eq_zero (Q : (EnDual (14 : ℚ)).toAffine.Point) :
    alphaDualHom (by norm_num : (14 : ℚ) ≠ 0) Q = 0 := by
  have hp7 : Nat.Prime 7 := by norm_num
  let S : Finset ℕ := {2, 7}
  have hS : ∀ p ∈ S, p.Prime := fun p hp => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact Nat.prime_two; exact hp7]
  have hsupp : ∀ Q' : (EnDual (14 : ℚ)).toAffine.Point, ∀ p : ℕ, p.Prime → p ∉ S →
      Even (padicValRat p (alphaDual 14 Q')) := by
    intro Q' p hp hpS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 14) (by norm_num) Q'
    have hp_sup : p ∉ supportPrimes 14 := by
      intro hs
      apply hpS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : p ∣ 2 ^ 2 * 7 := by simpa using hs.2.1
      rcases hp.dvd_mul.mp hdvd with h2d | h7d
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d)]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp7).mp h7d]; simp [S]
    have hpar := hmem p hp hp_sup
    change padicParity p (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hp, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 14) (by norm_num) S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual 14 Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd_14 : d ∣ 14 := by simpa [S] using oddSupportProd_dvd_prod S (alphaDual 14 Q)
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual 14 Q := alphaDual_pos 14 (by norm_num) Q
    have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p (alphaDual 14 Q)) := by
      intro p hp
      have ha_r : alphaDual 14 Q = r ^ 2 := by simpa [d, hd1] using ha_eq
      rw [ha_r]
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.pow]; push_cast; exact ⟨padicValRat p r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual 14 Q) _)) = 0
    rw [sqClass_eq_one_of_pos_even' hpos (by simpa using hall)]
    rfl
  · exfalso
    have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hd1)
    obtain ⟨q, hq_prime, hq_dvd_d⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
    have hnot_one : 1 = (d : ℚ) * r ^ 2 → False := by
      intro h1
      have hlt := congrArg (padicValRat q) h1
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨m, hm_eq⟩ := id hq_dvd_d
      have hq_ndvd_m : ¬ (q : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
        have hq2 : q ^ 2 ∣ 14 := dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd_14
        have hq_cases : q = 2 ∨ q = 7 := by
          have : q ∣ 2 * 7 := dvd_trans hq_dvd_d hd_dvd_14
          rcases hq_prime.dvd_mul.mp this with h2 | h7
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime hp7).mp h7)
        rcases hq_cases with rfl | rfl <;> norm_num at hq2
      have hm_pos : 0 < m := by
        by_contra hm0; have : m = 0 := by omega
        rw [this, mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hvm : padicValRat q (m : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hq_prime hq_ndvd_m
      rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast hq_prime.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' hq_prime,
          hvm,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt; omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (14 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 14 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_14 (show 14 ∣ 4 * 14 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * 14 ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 14) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        have hq_cases : q = 2 ∨ q = 7 := by
          have : q ∣ 2 * 7 := dvd_trans hq_dvd_d hd_dvd_14
          rcases hq_prime.dvd_mul.mp this with h2 | h7
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime hp7).mp h7)
        rcases hq_cases with rfl | rfl
        · have hd_mod4 : (d : ℤ) % 4 = 2 := by
            have h2d : 2 ∣ d := hq_dvd_d
            have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd_14) (by norm_num)
            omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨d₁, hd₁⟩ := id hq_dvd_d
            have hd1_odd : d₁ % 2 = 1 := by
              have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd_14) (by norm_num)
              omega
            have hcN_eq : d₁ * cN = 8 * 7 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
                calc 2 * (d₁ * cN) = d * cN := by rw [hd₁]; ring
                  _ = 4 * 14 ^ 2 := hcN.symm
                  _ = 2 * (8 * 7 ^ 2) := by norm_num)
            have hcop2 : Nat.Coprime 2 d₁ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
            have h8c : 8 ∣ cN :=
              (hcop2.pow_left 3).dvd_of_dvd_mul_left ⟨7 ^ 2, by simpa using hcN_eq⟩
            obtain ⟨c₁, hc₁⟩ := h8c
            have hc1_eq : d₁ * c₁ = 7 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 8 ≠ 0) (by
                calc 8 * (d₁ * c₁) = d₁ * (8 * c₁) := by ring
                  _ = d₁ * cN := by rw [hc₁]
                  _ = 8 * 7 ^ 2 := hcN_eq)
            have hc1_odd : c₁ % 2 = 1 := by
              have hmod := congrArg (· % 2) hc1_eq
              simp [Nat.mul_mod, hd1_odd] at hmod
              omega
            rw [hc₁]; omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        · have h7d : (7 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have h7c : (7 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree hp7
              (by norm_num) (by norm_num) (by exact_mod_cast hd_dvd_14) h7d hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp7 (by decide)
            (by norm_num) (by norm_num) h7d h7c hdc hcop heq

/-- Exact Mordell-Weil rank of `E_14 : y^2 = x^3 - 196 x` is `1`. -/
theorem mwRank_14_eq_one : mwRank 14 = 1 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (14 : ℚ) ≠ 0))) ≤ 8 := by
    have hcard : ({2, 7} : Finset ℕ).card = 2 := by decide
    have hle := card_range_alphaHom_le (n := 14) (by norm_num) {2, 7} alphaHom_14_mem_Q_S_2
    rw [hcard] at hle; exact hle
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (14 : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom (by norm_num : (14 : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext ((alphaDualHom_14_eq_zero Q₁).trans (alphaDualHom_14_eq_zero Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank 14 ≤ 8 := by
    calc 4 * 2 ^ mwRank 14
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (14 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (14 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 14 (by norm_num)
      _ ≤ 8 * 1 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hle : mwRank 14 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ mwRank 14 := by omega
    have h4 : 4 ≤ 2 ^ mwRank 14 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ mwRank 14 := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  have hge : 1 ≤ mwRank 14 :=
    mwRank_ge_of_linearIndependent (n := 14) (by norm_num) ![E14_P1] E14_P1_linearIndependent
  exact Nat.le_antisymm hle hge

end RankOneE14

end Bsd389a1
