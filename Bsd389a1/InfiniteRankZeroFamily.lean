import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Bsd389a1.ExactRankThreeE1254
import Bsd389a1.ExactRankZeroFamily

/-!
# Infinite Family of Rank-0 Congruent Number Curves (`p ≡ 3 (mod 8)`)

Proves that for every prime `p ≡ 3 (mod 8)`:
- `alphaDualHom_prime_mod_eight_eq_three_eq_zero`: `|range (alphaDualHom p)| ≤ 1`
- `mwRank_prime_mod_eight_eq_three`: `mwRank p = 0`
- `not_isCongruentNumber_prime_mod_eight_eq_three`: `¬ IsCongruentNumber p`

This establishes the first infinite family of non-congruent numbers in the project.
-/

namespace Bsd389a1

open WeierstrassCurve

section InfiniteRankZeroPrimes

private lemma no_primitive_sol_dual_d2_of_prime_mod_eight_eq_three
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * U ^ 4 + 2 * (p : ℤ) ^ 2 * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hp_ne2 : p ≠ 2 := by omega
  have h2W : (2 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + (p : ℤ) ^ 2 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp2Z.dvd_of_dvd_pow h2W
  have heq1 : U ^ 4 + (p : ℤ) ^ 2 * V ^ 4 = 2 * W₁ ^ 2 := by linarith
  have : Fact p.Prime := ⟨hp⟩
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]
    omega
  have h_sq_eq_two_mul_sq : ∀ x y : ZMod p, x ^ 2 = 2 * y ^ 2 → x = 0 ∧ y = 0 := by
    intro x y hxy
    by_cases hy : y = 0
    · subst hy
      rw [zero_pow two_ne_zero, mul_zero] at hxy
      exact ⟨sq_eq_zero_iff.mp hxy, rfl⟩
    · exfalso
      apply hnot_sq2
      refine ⟨x * y⁻¹, ?_⟩
      calc (2 : ZMod p) = (2 * y ^ 2) * (y ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy), mul_one]
        _ = x ^ 2 * (y ^ 2)⁻¹ := by rw [← hxy]
        _ = (x * y⁻¹) * (x * y⁻¹) := by ring
  have hz1 := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz1
  rw [ZMod.natCast_self] at hz1
  simp only [zero_pow two_ne_zero, zero_mul, add_zero] at hz1
  have hsol1 := h_sq_eq_two_mul_sq ((U : ZMod p) ^ 2) (W₁ : ZMod p) (by linear_combination hz1)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp (sq_eq_zero_iff.mp hsol1.1)
  have hpW1 : (p : ℤ) ∣ W₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd W₁ p).mp hsol1.2
  obtain ⟨U₁, rfl⟩ := id hpU
  obtain ⟨W₂, rfl⟩ := id hpW1
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq2 : (p : ℤ) ^ 2 * U₁ ^ 4 + V ^ 4 = 2 * W₂ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination heq1
  have hz2 := congrArg (Int.cast : ℤ → ZMod p) heq2
  push_cast at hz2
  rw [ZMod.natCast_self] at hz2
  simp only [zero_pow two_ne_zero, zero_mul, zero_add] at hz2
  have hsol2 := h_sq_eq_two_mul_sq ((V : ZMod p) ^ 2) (W₂ : ZMod p) (by linear_combination hz2)
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp (sq_eq_zero_iff.mp hsol2.1)
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma alphaHom_prime_mem_Q_S_2 {p : ℕ} (hp : p.Prime)
    (P : (En (p : ℚ)).toAffine.Point) :
    (alphaHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0) P).toMul ∈ Q_S_2 ({p} : Finset ℕ) := by
  intro q hq hq_ne
  rw [Finset.mem_singleton] at hq_ne
  change padicParity q (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hq]
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (p : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alpha_zero]; simp
  · by_cases hx : x = 0
    · subst hx; rw [Units.val_mk0, alpha_some_zero]; simp
    · rw [Units.val_mk0, alpha_some_ne_zero hx]
      have hq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := fun hd =>
        hq_ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd.mp hd))
      exact even_padicValRat_of_En_not_dvd (by exact_mod_cast hp.ne_zero) hq hq_ndvd hx
        ((En_equation_iff (p : ℚ) x y).mp hns.1)

private lemma alphaDualHom_prime_mod_eight_eq_three_apply_zero
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 3)
    (Q : (EnDual (p : ℚ)).toAffine.Point) :
    alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0) Q = 0 := by
  have hp_ne2 : p ≠ 2 := by omega
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let S : Finset ℕ := {2, p}
  have hS : ∀ q ∈ S, q.Prime := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> [exact Nat.prime_two; exact hp]
  have hsupp : ∀ Q' : (EnDual (p : ℚ)).toAffine.Point, ∀ q : ℕ, q.Prime → q ∉ S →
      Even (padicValRat q (alphaDual (p : ℚ) Q')) := by
    intro Q' q hq hqS
    have hmem := alphaDualHom_mem_Q_S_2 (n := (p : ℤ)) hpZ0 Q'
    have hq_sup : q ∉ supportPrimes p := by
      intro hs
      apply hqS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : q ∣ 2 * p := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using hs.2.1
      rcases hq.dvd_mul.mp hdvd with h2d | hpd
      · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hpd]; simp [S]
    have hpar := hmem q hq hq_sup
    change padicParity q (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hq, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := p) hpZ0 S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual (p : ℚ) Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd_2p : d ∣ 2 * p := by
    have h1 := oddSupportProd_dvd_prod S (alphaDual (p : ℚ) Q)
    have hprod : ∏ x ∈ S, x = 2 * p := Finset.prod_pair hp_ne2.symm
    rwa [hprod] at h1
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual (p : ℚ) Q := alphaDual_pos p hpQ0 Q
    have hall : ∀ q : ℕ, q.Prime → Even (padicValRat q (alphaDual (p : ℚ) Q)) := by
      intro q hq
      have ha_r : alphaDual (p : ℚ) Q = r ^ 2 := by
        have h1 : alphaDual (p : ℚ) Q = (d : ℚ) * r ^ 2 := ha_eq
        rw [h1, hd1]
        simp
      rw [ha_r]
      have : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.pow]
      push_cast
      exact ⟨padicValRat q r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual (p : ℚ) Q) _)) = 0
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
        have hq2_2p : q ^ 2 ∣ 2 * p :=
          dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd_2p
        have hq_2p : q ∣ 2 * p := dvd_trans hq_dvd_d hd_dvd_2p
        rcases hq_prime.dvd_mul.mp hq_2p with h2d | hpd
        · have hq2 := (Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2d
          subst hq2
          have h4 : 4 ∣ 2 * p := hq2_2p
          have h2p : 2 ∣ p := by omega
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hpd
          have hp2_2p : p ^ 2 ∣ 2 * p := hqp ▸ hq2_2p
          have hp_2 : p ∣ 2 := by
            rw [pow_two] at hp2_2p
            exact (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hp2_2p)
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_2)
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq
        omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hvm : padicValRat q (m : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hq_prime hq_ndvd_m
      rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by
            rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast hq_prime.ne_zero)
            (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' hq_prime,
          hvm,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt
      omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (p : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff (p : ℚ) X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_2p (show 2 * p ∣ 4 * p ^ 2 by
          refine ⟨2 * p, by ring⟩)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * (p : ℤ) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := p) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        by_cases hpd : p ∣ d
        · have hpdZ : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          obtain ⟨d₀, hd₀⟩ := hpd
          have hp_ndvd_d0 : ¬ p ∣ d₀ := by
            intro hp_d0
            have h1 : p * d₀ ∣ p * 2 := hd₀ ▸ (by simpa [mul_comm] using hd_dvd_2p)
            have h2 : d₀ ∣ 2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            have hp2 : p ∣ 2 := dvd_trans hp_d0 h2
            exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
          have hp_ndvd_d0Z : ¬ (p : ℤ) ∣ (d₀ : ℤ) := fun hd => hp_ndvd_d0 (Int.natCast_dvd.mp hd)
          have hpcZ : (p : ℤ) ∣ (cN : ℤ) := by
            have hdiv : (p : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
              refine ⟨4, ?_⟩
              apply mul_left_cancel₀ hpZ0
              calc (p : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
                    rw [hd₀, Nat.cast_mul]; ring
                _ = 4 * (p : ℤ) ^ 2 := hdc
                _ = (p : ℤ) * ((p : ℤ) * 4) := by ring
            exact (hpZ.dvd_or_dvd hdiv).resolve_left hp_ndvd_d0Z
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp (by omega)
            (dvd_refl _) (fun hsq => by
              have hsqN : p ^ 2 ∣ p := Int.natCast_dvd.mp hsq
              rw [pow_two] at hsqN
              have : p ∣ 1 := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using hsqN)
              exact hp.not_dvd_one this)
            hpdZ hpcZ hdc hcop heq
        · have hd_dvd_2 : d ∣ 2 := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd_dvd_2p
          have hd_eq2 : d = 2 := by
            have : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd_2
            omega
          have hc_eq : cN = 2 * p ^ 2 := by
            apply mul_left_cancel₀ (by norm_num : 2 ≠ 0)
            calc 2 * cN = d * cN := by rw [hd_eq2]
              _ = 4 * p ^ 2 := hcN.symm
              _ = 2 * (2 * p ^ 2) := by ring
          have heq' : W ^ 2 = 2 * U ^ 4 + 2 * (p : ℤ) ^ 2 * V ^ 4 := by
            rw [hd_eq2, hc_eq] at heq
            simpa [Nat.cast_mul, Nat.cast_pow] using heq
          exact no_primitive_sol_dual_d2_of_prime_mod_eight_eq_three hp h8 hcop heq'

/-- For every prime `p ≡ 3 (mod 8)`, the dual 2-descent image `alphaDualHom p` is trivial. -/
theorem alphaDualHom_prime_mod_eight_eq_three_eq_zero
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 3) :
    Nat.card (Set.range (alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) ≤ 1 := by
  let f : Set.range (alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0)) → Unit :=
    fun _ => ()
  have hf : Function.Injective f := by
    rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
    exact Subtype.ext
      ((alphaDualHom_prime_mod_eight_eq_three_apply_zero p hp h8 Q₁).trans
       (alphaDualHom_prime_mod_eight_eq_three_apply_zero p hp h8 Q₂).symm)
  simpa using Nat.card_le_card_of_injective f hf

/-- **Infinite Rank-0 Family**: for every prime `p ≡ 3 (mod 8)`, `mwRank p = 0`. -/
theorem mwRank_prime_mod_eight_eq_three
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 3) : mwRank p = 0 := by
  have h1 : Nat.card (Set.range (alphaHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := p) (by exact_mod_cast hp.ne_zero) {p}
      (alphaHom_prime_mem_Q_S_2 hp)
  have h2 := alphaDualHom_prime_mod_eight_eq_three_eq_zero p hp h8
  have hbound : 4 * 2 ^ mwRank p ≤ 4 := by
    calc 4 * 2 ^ mwRank p
        ≤ Nat.card (Set.range (alphaHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le p (by exact_mod_cast hp.ne_zero)
      _ ≤ 4 * 1 := Nat.mul_le_mul h1 h2
      _ = 4 := by norm_num
  have hpow : 2 ^ mwRank p ≤ 1 := by omega
  by_contra hne
  have h2le : 2 ≤ 2 ^ mwRank p := Nat.le_self_pow hne 2
  omega

private lemma zmod3_sq_eq_one_of_ne_zero : ∀ z : ZMod 3, z ≠ 0 → z ^ 2 = 1 := by decide
private lemma zmod3_curve_y_eq_zero : ∀ x y : ZMod 3, y ^ 2 = x ^ 3 - x → y = 0 := by decide

/-- **Infinite Family of Non-Congruent Numbers**:
no prime `p ≡ 3 (mod 8)` is a congruent number. -/
theorem not_isCongruentNumber_prime_mod_eight_eq_three
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 3) : ¬ IsCongruentNumber p := by
  by_cases hp3 : p = 3
  · subst hp3
    exact not_isCongruentNumber_three
  · have h3_ndvd : ¬ (3 : ℤ) ∣ 2 * (p : ℤ) := by
      intro hd
      have h3N : 3 ∣ 2 * p := Int.natCast_dvd.mp hd
      rcases Nat.prime_three.dvd_mul.mp h3N with h2 | hp'
      · norm_num at h2
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp').symm
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hmod3_sq1 : ((p : ℤ) : ZMod 3) ^ 2 = 1 := by
      have hp0 : ((p : ℤ) : ZMod 3) ≠ 0 := by
        intro h0
        have : (3 : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp h0
        exact h3_ndvd (dvd_mul_of_dvd_right this 2)
      exact zmod3_sq_eq_one_of_ne_zero _ hp0
    have hmod3 : ∀ R : (EnZMod ((p : ℤ) : ZMod 3)).toAffine.Point, R + R = 0 := by
      intro R
      rcases R with _ | ⟨x, y, hns⟩
      · exact zero_add 0
      · have hcurve := (EnZMod_equation_iff ((p : ℤ) : ZMod 3) x y).mp hns.1
        rw [hmod3_sq1, one_mul] at hcurve
        have hy0 : y = 0 := zmod3_curve_y_eq_zero x y hcurve
        subst hy0
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hall := En_all_two_torsion_of_rank_zero_and_mod_p (n := p) hpZ_pos
      (mwRank_prime_mod_eight_eq_three p hp h8) (p := 3) (by decide) h3_ndvd hmod3
    rw [congruent_iff_exists_non_two_torsion p hpZ_pos]
    rintro ⟨P, hP⟩
    exact hP (hall P)

end InfiniteRankZeroPrimes

end Bsd389a1
