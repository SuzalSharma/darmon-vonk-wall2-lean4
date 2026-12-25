import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Bsd389a1.ExactRankThreeE1254
import Bsd389a1.ExactRankTwoMoreCurves
import Bsd389a1.TamagawaAndLocalBsd

/-!
# Second Infinite Family of Rank-0 Non-Congruent Numbers (`2 * p`, `p ≡ 5 (mod 8)`)

Proves that for every prime `p ≡ 5 (mod 8)`:
- `no_fourth_power_eq_neg_one_mod_prime_mod_eight_eq_five`: `∀ x : ZMod p, x ^ 4 ≠ -1`
- `alphaDualHom_two_mul_prime_mod_eight_eq_five_eq_zero`: `|range (alphaDualHom (2 * p))| ≤ 1`
- `card_range_alphaHom_two_mul_prime_mod_eight_eq_five_le_seven`: `|range (alphaHom (2 * p))| ≤ 7`
- `mwRank_two_mul_prime_mod_eight_eq_five`: `mwRank (2 * p) = 0`
- `not_isCongruentNumber_two_mul_prime_mod_eight_eq_five`: `¬ IsCongruentNumber (2 * p)`
-/

namespace Bsd389a1

open WeierstrassCurve

section InfiniteRankZeroTwoMulPrimes

/-- In `ZMod p` for a prime `p ≡ 5 (mod 8)`, `-1` is not a fourth power. -/
lemma no_fourth_power_eq_neg_one_mod_prime_mod_eight_eq_five
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) :
    ∀ x : ZMod p, x ^ 4 ≠ -1 := by
  intro x hx
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num : 4 ≠ 0)] at hx
    have h10 : (1 : ZMod p) = 0 := by rw [← neg_neg (1 : ZMod p), ← hx, neg_zero]
    exact one_ne_zero h10
  have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
  have hp1 : p - 1 = 4 * (2 * k + 1) := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hpow : x ^ (p - 1) = -1 := by
    rw [hp1, pow_mul, hx]
    exact hodd.neg_one_pow
  have h1neg1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow
  have h20 : ((2 : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination h1neg1
  have hp2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h20
  have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hp2)
  omega

private lemma no_primitive_sol_dual_dp_of_prime_mod_eight_eq_five
    {p : ℕ} (hp : Nat.Prime p) (h8 : p % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (p : ℤ) * U ^ 4 + 16 * (p : ℤ) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpW2 : (p : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 16 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq1 : (p : ℤ) * W₁ ^ 2 = U ^ 4 + 16 * V ^ 4 := by
    apply mul_left_cancel₀ hp0
    linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul] at hz
  have hfour : (U : ZMod p) ^ 4 + (2 * (V : ZMod p)) ^ 4 = 0 := by
    linear_combination -hz
  have h2V0 : (2 * (V : ZMod p)) = 0 := by
    by_contra hne
    have hcontra := no_fourth_power_eq_neg_one_mod_prime_mod_eight_eq_five p hp h8
      ((U : ZMod p) * (2 * (V : ZMod p))⁻¹)
    apply hcontra
    have h4ne : (2 * (V : ZMod p)) ^ 4 ≠ 0 := pow_ne_zero 4 hne
    calc ((U : ZMod p) * (2 * (V : ZMod p))⁻¹) ^ 4
        = (U : ZMod p) ^ 4 * ((2 * (V : ZMod p)) ^ 4)⁻¹ := by
          rw [mul_pow, ← inv_pow]
      _ = (-(2 * (V : ZMod p)) ^ 4) * ((2 * (V : ZMod p)) ^ 4)⁻¹ := by
          rw [show (U : ZMod p) ^ 4 = -(2 * (V : ZMod p)) ^ 4 by linear_combination hfour]
      _ = -1 := by
          rw [neg_mul, mul_inv_cancel₀ h4ne]
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hp2)
    omega
  have hV0 : (V : ZMod p) = 0 := (mul_eq_zero.mp h2V0).resolve_left h2ne0
  have hU40 : (U : ZMod p) ^ 4 = 0 := by
    rw [h2V0, zero_pow (by norm_num : 4 ≠ 0), add_zero] at hfour
    exact hfour
  have hU20 : (U : ZMod p) ^ 2 = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU40 : ((U : ZMod p) ^ 2) * ((U : ZMod p) ^ 2) = 0)
  have hU0 : (U : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU20 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma alphaDualHom_two_mul_prime_mod_eight_eq_five_apply_zero
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5)
    (Q : (EnDual ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point) :
    alphaDualHom (by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne' :
      ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0) Q = 0 := by
  have hp_ne2 : p ≠ 2 := by omega
  have h2pZ0 : (2 * (p : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have h2pQ0 : ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  let S : Finset ℕ := {2, p}
  have hS : ∀ q ∈ S, q.Prime := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> [exact Nat.prime_two; exact hp]
  have hsupp : ∀ Q' : (EnDual ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point,
      ∀ q : ℕ, q.Prime → q ∉ S →
      Even (padicValRat q (alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q')) := by
    intro Q' q hq hqS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 2 * (p : ℤ)) h2pZ0 Q'
    have hq_sup : q ∉ supportPrimes (2 * (p : ℤ)) := by
      intro hs
      apply hqS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : q ∣ 2 * (2 * p) := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using hs.2.1
      rcases hq.dvd_mul.mp hdvd with h2d | h2pd
      · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d]; simp [S]
      · rcases hq.dvd_mul.mp h2pd with h2d' | hpd
        · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d']; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hpd]; simp [S]
    have hpar := hmem q hq hq_sup
    change padicParity q (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hq, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ :=
    dual_sqClass_oddSupport_equation (n := 2 * (p : ℤ)) h2pZ0 S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd_2p : d ∣ 2 * p := by
    have h1 := oddSupportProd_dvd_prod S (alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q)
    have hprod : ∏ x ∈ S, x = 2 * p := Finset.prod_pair hp_ne2.symm
    rwa [hprod] at h1
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q :=
      alphaDual_pos ((2 * (p : ℤ) : ℤ) : ℚ) h2pQ0 Q
    have hall : ∀ q : ℕ, q.Prime →
        Even (padicValRat q (alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q)) := by
      intro q hq
      have ha_r : alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q = r ^ 2 := by
        have h1 : alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q = (d : ℚ) * r ^ 2 := ha_eq
        rw [h1, hd1]
        simp
      rw [ha_r]
      have : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.pow]
      push_cast
      exact ⟨padicValRat q r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk
      (Units.mk0 (alphaDual ((2 * (p : ℤ) : ℤ) : ℚ) Q) _)) = 0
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
    · rw [show (Affine.Point.zero : (EnDual ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff ((2 * (p : ℤ) : ℤ) : ℚ) X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_2p (show 2 * p ∣ 4 * (2 * p) ^ 2 by
          refine ⟨8 * p, by ring⟩)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * (2 * (p : ℤ)) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 2 * (p : ℤ)) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        by_cases h2d : 2 ∣ d
        · have hd_mod4 : (d : ℤ) % 4 = 2 := by
            obtain ⟨d₀, hd₀⟩ := h2d
            have hd0_dvd_p : d₀ ∣ p :=
              (Nat.mul_dvd_mul_iff_left (by norm_num)).mp (hd₀ ▸ hd_dvd_2p)
            rcases hp.eq_one_or_self_of_dvd d₀ hd0_dvd_p with hd0_1 | hd0_p
            · rw [hd₀, hd0_1]; norm_num
            · rw [hd₀, hd0_p]; omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨d₀, hd₀⟩ := h2d
            have hd0_dvd_p : d₀ ∣ p :=
              (Nat.mul_dvd_mul_iff_left (by norm_num)).mp (hd₀ ▸ hd_dvd_2p)
            rcases hp.eq_one_or_self_of_dvd d₀ hd0_dvd_p with hd0_1 | hd0_p
            · have hd2 : d = 2 := by rw [hd₀, hd0_1]
              have hc8p2 : cN = 8 * p ^ 2 := by
                apply mul_left_cancel₀ (by norm_num : 2 ≠ 0)
                calc 2 * cN = d * cN := by rw [hd2]
                  _ = 4 * (2 * p) ^ 2 := hcN.symm
                  _ = 2 * (8 * p ^ 2) := by ring
              rw [hc8p2]
              have hp2_mod2 : p ^ 2 % 2 = 1 := by
                have hp_odd : p % 2 = 1 := by omega
                rw [pow_two, Nat.mul_mod, hp_odd]
              have : (8 * p ^ 2 : ℕ) % 16 = 8 := by omega
              omega
            · have hd2p : d = 2 * p := by rw [hd₀, hd0_p]
              have hc8p : cN = 8 * p := by
                apply mul_left_cancel₀ (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
                calc (2 * p) * cN = d * cN := by rw [hd2p]
                  _ = 4 * (2 * p) ^ 2 := hcN.symm
                  _ = (2 * p) * (8 * p) := by ring
              rw [hc8p]
              have hp_odd : p % 2 = 1 := by omega
              have : (8 * p : ℕ) % 16 = 8 := by omega
              omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        · have hd_dvd_p : d ∣ p :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left hd_dvd_2p
          have hd_eq_p : d = p := (hp.eq_one_or_self_of_dvd d hd_dvd_p).resolve_left hd1
          have hc_eq : cN = 16 * p := by
            apply mul_left_cancel₀ hp.ne_zero
            calc p * cN = d * cN := by rw [hd_eq_p]
              _ = 4 * (2 * p) ^ 2 := hcN.symm
              _ = p * (16 * p) := by ring
          have heq' : W ^ 2 = (p : ℤ) * U ^ 4 + 16 * (p : ℤ) * V ^ 4 := by
            rw [hd_eq_p, hc_eq] at heq
            simpa [Nat.cast_mul] using heq
          exact no_primitive_sol_dual_dp_of_prime_mod_eight_eq_five hp h8 hcop heq'

/-- For every prime `p ≡ 5 (mod 8)`, the dual 2-descent image `alphaDualHom (2 * p)` is trivial. -/
theorem alphaDualHom_two_mul_prime_mod_eight_eq_five_eq_zero
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) :
    Nat.card (Set.range (alphaDualHom
      (by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne' :
        (2 * (p : ℚ)) ≠ 0))) ≤ 1 := by
  have hcongr : ∀ {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
      Nat.card (Set.range (alphaDualHom ha)) = Nat.card (Set.range (alphaDualHom hb)) := by
    rintro a _ ha hb rfl; rfl
  rw [hcongr _ _ (show 2 * (p : ℚ) = ((2 * (p : ℤ) : ℤ) : ℚ) by push_cast; rfl)]
  let f : Set.range (alphaDualHom
      (by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne' :
        ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0)) → Unit := fun _ => ()
  have hf : Function.Injective f := by
    rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
    exact Subtype.ext
      ((alphaDualHom_two_mul_prime_mod_eight_eq_five_apply_zero p hp h8 Q₁).trans
       (alphaDualHom_two_mul_prime_mod_eight_eq_five_apply_zero p hp h8 Q₂).symm)
  simpa using Nat.card_le_card_of_injective f hf

private lemma no_primitive_sol_primary_dp_of_prime_mod_eight_eq_five
    {p : ℕ} (hp : Nat.Prime p) (h8 : p % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (p : ℤ) * U ^ 4 - 4 * (p : ℤ) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpW2 : (p : ℤ) ∣ W ^ 2 := ⟨U ^ 4 - 4 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq1 : (p : ℤ) * W₁ ^ 2 = U ^ 4 - 4 * V ^ 4 := by
    apply mul_left_cancel₀ hp0
    linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul] at hz
  have hfac : ((U : ZMod p) ^ 2 - 2 * (V : ZMod p) ^ 2) *
      ((U : ZMod p) ^ 2 + 2 * (V : ZMod p) ^ 2) = 0 := by
    linear_combination -hz
  have hp_ne2 : p ≠ 2 := by omega
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]
    omega
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hnot_sq_neg2 : ¬ IsSquare (-2 : ZMod p) := by
    intro ⟨z, hz2⟩
    apply hnot_sq2
    obtain ⟨i, hi⟩ := hsq_neg1
    refine ⟨i * z, ?_⟩
    calc (2 : ZMod p) = (-1) * (-2) := by ring
      _ = (i * i) * (z * z) := by rw [← hi, ← hz2]
      _ = (i * z) * (i * z) := by ring
  have hV0 : (V : ZMod p) = 0 := by
    by_contra hV_ne
    rcases mul_eq_zero.mp hfac with h1 | h2
    · apply hnot_sq2
      refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
      have hV2 : (V : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      calc (2 : ZMod p) = (2 * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
        _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [show 2 * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h1]
        _ = ((U : ZMod p) * (V : ZMod p)⁻¹) * ((U : ZMod p) * (V : ZMod p)⁻¹) := by ring
    · apply hnot_sq_neg2
      refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
      have hV2 : (V : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      calc (-2 : ZMod p) = (-2 * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
        _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [show -2 * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h2]
        _ = ((U : ZMod p) * (V : ZMod p)⁻¹) * ((U : ZMod p) * (V : ZMod p)⁻¹) := by ring
  have hU4 : (U : ZMod p) ^ 4 = 0 := by
    rw [hV0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero] at hfac
    linear_combination hfac
  have hU2 : (U : ZMod p) ^ 2 = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU4 : ((U : ZMod p) ^ 2) * ((U : ZMod p) ^ 2) = 0)
  have hU0 : (U : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU2 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

/-- For every prime `p ≡ 5 (mod 8)`, `|range (alphaHom (2 * p))| ≤ 7` (excluding `d = p`). -/
theorem card_range_alphaHom_two_mul_prime_mod_eight_eq_five_le_seven
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) :
    Nat.card (Set.range (alphaHom
      (by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne' :
        (2 * (p : ℚ)) ≠ 0))) ≤ 7 := by
  let hnZ : (2 * (p : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  let hnQ : (2 * (p : ℚ)) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne2 : p ≠ 2 := by omega
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let A := Bool × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let target : A := (true, 1, Multiplicative.ofAdd 1)
  let T := { z : A // z ≠ target }
  have hne : ∀ y : Set.range (alphaHom hnQ),
      ((decide (0 < (u y : ℚ)), padicParity 2 (QuotientGroup.mk (u y)),
        padicParity p (QuotientGroup.mk (u y))) : A) ≠ target := by
    intro y heq
    obtain ⟨P, hP⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alpha (2 * (p : ℚ)) P)
          (alpha_ne_zero (2 * (p : ℚ)) P)) := by
      rw [hu y, ← hP]; rfl
    have hsgn : decide (0 < (u y : ℚ)) = true := congrArg Prod.fst heq
    have hpos_u : 0 < (u y : ℚ) := by simpa using hsgn
    obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
    rw [Units.val_mk0] at hcu
    have hpos : 0 < alpha (2 * (p : ℚ)) P := by
      have : 0 < alpha (2 * (p : ℚ)) P * c ^ 2 := hcu ▸ hpos_u
      exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hc)).mp this
    have hp_val : ∀ q : ℕ, q.Prime →
        padicParity q (QuotientGroup.mk (Units.mk0 (alpha (2 * (p : ℚ)) P)
          (alpha_ne_zero (2 * (p : ℚ)) P))) =
          padicParity q (QuotientGroup.mk (u y)) := fun q _ => congrArg (padicParity q) hmk.symm
    have h2 : Even (padicValRat 2 (alpha (2 * (p : ℚ)) P)) := by
      rw [← Units.val_mk0 (alpha_ne_zero (2 * (p : ℚ)) P),
          ← padicParity_mk_eq_one_iff Nat.prime_two, hp_val 2 Nat.prime_two]
      exact congrArg (fun z : A => z.2.1) heq
    have hp_odd : Odd (padicValRat p (alpha (2 * (p : ℚ)) P)) := by
      rw [← Int.not_even_iff_odd]
      intro hev
      rw [← Units.val_mk0 (alpha_ne_zero (2 * (p : ℚ)) P),
          ← padicParity_mk_eq_one_iff hp, hp_val p hp] at hev
      have hpeq : padicParity p (QuotientGroup.mk (u y)) = Multiplicative.ofAdd 1 :=
        congrArg (fun z : A => z.2.2) heq
      rw [hpeq] at hev
      exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) hev
    have hother : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p →
        Even (padicValRat q (alpha (2 * (p : ℚ)) P)) := by
      intro q hq hq2 hqp
      have hq_ndvd : ¬ (q : ℤ) ∣ (2 * (p : ℤ)) := by
        intro hd
        have hdN : q ∣ 2 * p := by
          have hd' : (q : ℤ) ∣ ((2 * p : ℕ) : ℤ) := by simpa [Nat.cast_mul] using hd
          exact Int.natCast_dvd.mp hd'
        rcases hq.dvd_mul.mp hdN with h2d | hpd
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d)
        · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpd)
      rcases P with _ | ⟨x, y, hns⟩
      · rw [show (Affine.Point.zero : (En (2 * (p : ℚ))).toAffine.Point) = 0 from rfl,
            alpha_zero]
        simp
      · by_cases hx : x = 0
        · subst hx; rw [alpha_some_zero]; simp
        · rw [alpha_some_ne_zero hx]
          exact even_padicValRat_of_En_not_dvd hnZ hq hq_ndvd hx
            (by simpa [Int.cast_mul] using (En_equation_iff (2 * (p : ℚ)) x y).mp hns.1)
    have hdiv : ∀ q : ℕ, q.Prime → q ≠ p →
        Even (padicValRat q (alpha (2 * (p : ℚ)) P / (p : ℚ))) := by
      intro q hq hqp
      have : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.div (alpha_ne_zero (2 * (p : ℚ)) P) (by exact_mod_cast hp.ne_zero)]
      have hvp : padicValRat q (p : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hq (fun (hd : (q : ℤ) ∣ (p : ℤ)) =>
          hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd.mp hd)))
      rw [hvp, sub_zero]
      by_cases hq2 : q = 2
      · subst hq2; exact h2
      · exact hother q hq hq2 hqp
    have hvp_even : Even (padicValRat p (alpha (2 * (p : ℚ)) P / (p : ℚ))) := by
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.div (alpha_ne_zero (2 * (p : ℚ)) P) (by exact_mod_cast hp.ne_zero),
          padicValRat_prime_self' hp]
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by rw [hk]; ring⟩
    have heven_all : ∀ q : ℕ, q.Prime →
        Even (padicValRat q (alpha (2 * (p : ℚ)) P / (p : ℚ))) := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp; exact hvp_even
      · exact hdiv q hq hqp
    have hpos_div : 0 < alpha (2 * (p : ℚ)) P / (p : ℚ) :=
      div_pos hpos (by exact_mod_cast hp.pos)
    have hmk1 : QuotientGroup.mk (Units.mk0 (alpha (2 * (p : ℚ)) P / (p : ℚ)) hpos_div.ne') =
        (1 : SqClass) := sqClass_eq_one_of_pos_even' hpos_div heven_all
    obtain ⟨r, hr0, hr_eq⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk1
    rw [Units.val_mk0, Units.val_one, one_mul] at hr_eq
    have ha_eq : alpha (2 * (p : ℚ)) P = (p : ℚ) * r ^ 2 := by
      have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← hr_eq]
      field_simp [hpQ0]
    have hnot_p : ∀ s : ℚ, s ≠ 0 → (1 : ℚ) = (p : ℚ) * s ^ 2 → False := by
      intro s hs0 hs1
      have : Fact p.Prime := ⟨hp⟩
      have hv := congrArg (padicValRat p) hs1
      rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) (pow_ne_zero 2 hs0),
          padicValRat_prime_self' hp, padicValRat.pow, padicValRat.one] at hv
      push_cast at hv
      omega
    have hnot_neg_p : ∀ s : ℚ, s ≠ 0 → (-1 : ℚ) = (p : ℚ) * s ^ 2 → False := by
      intro s hs0 hs1
      have hpos_rhs : 0 < (p : ℚ) * s ^ 2 :=
        mul_pos (by exact_mod_cast hp.pos) (sq_pos_of_ne_zero hs0)
      linarith
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En (2 * (p : ℚ))).toAffine.Point) = 0 from rfl,
          alpha_zero] at ha_eq
      exact hnot_p r hr0 ha_eq
    · by_cases hx : x = 0
      · subst hx
        rw [alpha_some_zero] at ha_eq
        exact hnot_neg_p r hr0 ha_eq
      · rw [alpha_some_ne_zero hx] at ha_eq
        have hdc : (p : ℤ) * (-4 * (p : ℤ)) = -((2 * (p : ℤ)) ^ 2) := by ring
        obtain ⟨W, U, V, hcop, heq_int⟩ :=
          primary_sqClass_int_equation (n := 2 * (p : ℤ)) (d := (p : ℤ))
            (c := -4 * (p : ℤ)) (by exact_mod_cast hp.ne_zero) hdc
            (fun k hk => hpZ.dvd_of_dvd_pow hk) hx
            (by simpa [Int.cast_mul] using (En_equation_iff (2 * (p : ℚ)) x y).mp hns.1) hr0 ha_eq
        have heq_int' : W ^ 2 = (p : ℤ) * U ^ 4 - 4 * (p : ℤ) * V ^ 4 := by
          linear_combination heq_int
        exact no_primitive_sol_primary_dp_of_prime_mod_eight_eq_five hp h8 hcop heq_int'
  let f : Set.range (alphaHom hnQ) → T := fun y =>
    ⟨(decide (0 < (u y : ℚ)), padicParity 2 (QuotientGroup.mk (u y)),
      padicParity p (QuotientGroup.mk (u y))), hne y⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have h' : ((decide (0 < (u y₁ : ℚ)), padicParity 2 (QuotientGroup.mk (u y₁)),
        padicParity p (QuotientGroup.mk (u y₁))) : A) =
        (decide (0 < (u y₂ : ℚ)), padicParity 2 (QuotientGroup.mk (u y₂)),
        padicParity p (QuotientGroup.mk (u y₂))) := congrArg Subtype.val h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h'
    have hpar2 : padicParity 2 (QuotientGroup.mk (u y₁)) =
        padicParity 2 (QuotientGroup.mk (u y₂)) := congrArg (fun z : A => z.2.1) h'
    have hparp : padicParity p (QuotientGroup.mk (u y₁)) =
        padicParity p (QuotientGroup.mk (u y₂)) := congrArg (fun z : A => z.2.2) h'
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      have hu1_ne : (u y₁ : ℚ) ≠ 0 := (u y₁).ne_zero
      have hu2_ne : (u y₂ : ℚ) ≠ 0 := (u y₂).ne_zero
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      by_cases h1 : 0 < (u y₁ : ℚ)
      · have h2 : 0 < (u y₂ : ℚ) := by
          have : decide (0 < (u y₂ : ℚ)) = true := hsgn.symm.trans (decide_eq_true h1)
          simpa using this
        exact mul_pos (inv_pos.mpr h1) h2
      · have h1neg : (u y₁ : ℚ) < 0 := lt_of_le_of_ne (le_of_not_gt h1) hu1_ne
        have h2not : ¬ 0 < (u y₂ : ℚ) := by
          have : decide (0 < (u y₂ : ℚ)) = false := hsgn.symm.trans (decide_eq_false h1)
          simpa using this
        have h2neg : (u y₂ : ℚ) < 0 := lt_of_le_of_ne (le_of_not_gt h2not) hu2_ne
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1neg) h2neg
    have hv_even : ∀ q : ℕ, q.Prime → Even (padicValRat q (v : ℚ)) := by
      intro q hq
      rw [← padicParity_mk_eq_one_iff hq]
      have hmul : padicParity q (QuotientGroup.mk v) =
          (padicParity q (QuotientGroup.mk (u y₁)))⁻¹ * padicParity q (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            map_mul, map_inv]
      rw [hmul]
      by_cases hq2 : q = 2
      · subst hq2; rw [hpar2, inv_mul_cancel]
      · by_cases hqp : q = p
        · subst hqp; rw [hparp, inv_mul_cancel]
        · obtain ⟨P₁, hP₁⟩ := y₁.2
          obtain ⟨P₂, hP₂⟩ := y₂.2
          have hq_ndvd : ¬ (q : ℤ) ∣ (2 * (p : ℤ)) := by
            intro hd
            have hdN : q ∣ 2 * p := Int.natCast_dvd.mp (by simpa [Nat.cast_mul] using hd)
            rcases hq.dvd_mul.mp hdN with h2d | hpd
            · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d)
            · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpd)
          have hpar_P : ∀ P : (En (2 * (p : ℚ))).toAffine.Point,
              padicParity q (alphaHom hnQ P).toMul = 1 := by
            intro P
            change padicParity q (QuotientGroup.mk _) = 1
            rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
            rcases P with _ | ⟨x, y, hns⟩
            · rw [show (Affine.Point.zero : (En (2 * (p : ℚ))).toAffine.Point) = 0 from rfl,
                  alpha_zero]
              simp
            · by_cases hx : x = 0
              · subst hx; rw [alpha_some_zero]; simp
              · rw [alpha_some_ne_zero hx]
                exact even_padicValRat_of_En_not_dvd hnZ hq hq_ndvd hx
                  (by simpa [Int.cast_mul] using (En_equation_iff (2 * (p : ℚ)) x y).mp hns.1)
          have hq₁ : padicParity q (QuotientGroup.mk (u y₁)) = 1 := by
            rw [hu y₁, ← hP₁]; exact hpar_P P₁
          have hq₂ : padicParity q (QuotientGroup.mk (u y₂)) = 1 := by
            rw [hu y₂, ← hP₂]; exact hpar_P P₂
          rw [hq₁, hq₂, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq_u : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    apply Subtype.ext
    apply Additive.toMul.injective
    rw [← hu y₁, ← hu y₂, heq_u]
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcardA : Fintype.card A = 8 := by
    simp only [A, Fintype.card_prod, Fintype.card_bool, hcardM]
  classical
  have hcardT : Nat.card T = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcardA]
    simp
  exact hle.trans_eq hcardT

/-- **Second Infinite Rank-0 Family**: for every prime `p ≡ 5 (mod 8)`, `mwRank (2 * p) = 0`. -/
theorem mwRank_two_mul_prime_mod_eight_eq_five
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) : mwRank (2 * p) = 0 := by
  have h2p0 : (2 * (p : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have h1 := card_range_alphaHom_two_mul_prime_mod_eight_eq_five_le_seven p hp h8
  have h2 := alphaDualHom_two_mul_prime_mod_eight_eq_five_eq_zero p hp h8
  have h1' : Nat.card (Set.range (alphaHom (by exact_mod_cast h2p0 :
      ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 7 := by
    have hcongr : ∀ {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
        Nat.card (Set.range (alphaHom ha)) = Nat.card (Set.range (alphaHom hb)) := by
      rintro a _ ha hb rfl; rfl
    rw [hcongr _ _ (by push_cast; rfl)]
    exact h1
  have h2' : Nat.card (Set.range (alphaDualHom (by exact_mod_cast h2p0 :
      ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 1 := by
    have hcongr : ∀ {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
        Nat.card (Set.range (alphaDualHom ha)) = Nat.card (Set.range (alphaDualHom hb)) := by
      rintro a _ ha hb rfl; rfl
    rw [hcongr _ _ (by push_cast; rfl)]
    exact h2
  have hbound : 4 * 2 ^ mwRank (2 * p) ≤ 7 := by
    calc 4 * 2 ^ mwRank (2 * p)
        ≤ Nat.card (Set.range (alphaHom (by exact_mod_cast h2p0 : ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by exact_mod_cast h2p0 : ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le (2 * p) h2p0
      _ ≤ 7 * 1 := Nat.mul_le_mul h1' h2'
      _ = 7 := by norm_num
  have hpow : 2 ^ mwRank (2 * p) ≤ 1 := by omega
  by_contra hne
  have h2le : 2 ≤ 2 ^ mwRank (2 * p) := Nat.le_self_pow hne 2
  omega

/-- **Second Infinite Family of Non-Congruent Numbers**:
for every prime `p ≡ 5 (mod 8)`, `2 * p` is not a congruent number. -/
theorem not_isCongruentNumber_two_mul_prime_mod_eight_eq_five
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) : ¬ IsCongruentNumber (2 * p) := by
  have h2p_pos : (0 : ℤ) < (2 * (p : ℤ)) :=
    by exact_mod_cast mul_pos (by norm_num : 0 < 2) hp.pos
  have h2p_ne0 : 2 * p ≠ 0 := (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have hrank : mwRank (2 * p) = 0 := mwRank_two_mul_prime_mod_eight_eq_five p hp h8
  have : Module.Finite ℤ ((En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil (2 * p) h2p_pos.ne')
  have hfin : ∀ P : (En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point,
      ∃ m : ℤ, m ≠ 0 ∧ m • P = 0 :=
    Module.finrank_eq_zero_iff.mp hrank
  have hall : ∀ P : (En ((2 * p : ℕ) : ℚ)).toAffine.Point, P + P = 0 := by
    intro P
    let P' : (En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point := by
      simpa [Nat.cast_mul, Int.cast_mul] using P
    obtain ⟨m, hm0, hmP⟩ := hfin P'
    have hmP_nat : m • P = 0 := by
      have hcast := congrArg (fun Q : (En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point =>
        (cast (by simp [Nat.cast_mul, Int.cast_mul]) Q : (En ((2 * p : ℕ) : ℚ)).toAffine.Point)) hmP
      simpa [P'] using hcast
    have htor : P ∈ AddCommGroup.torsion ((En ((2 * p : ℕ) : ℚ)).toAffine.Point) := by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m.natAbs, Int.natAbs_pos.mpr hm0, by
        rcases Int.natAbs_eq m with hpos | hneg
        · have h1 : (m.natAbs : ℤ) • P = 0 := by rw [← hpos]; exact hmP_nat
          simpa using h1
        · have h1 : -((m.natAbs : ℤ) • P) = 0 := by rw [← neg_smul, ← hneg]; exact hmP_nat
          have h2 : (m.natAbs : ℤ) • P = 0 := neg_eq_zero.mp h1
          simpa using h2⟩
    exact En_torsion_eq_two_torsion h2p_ne0 P htor
  rw [congruent_iff_exists_non_two_torsion (2 * p) h2p_pos]
  rintro ⟨P, hP⟩
  exact hP (by
    have hcast := hall (by simpa [Nat.cast_mul, Int.cast_mul] using P)
    simpa [Nat.cast_mul, Int.cast_mul] using hcast)

end InfiniteRankZeroTwoMulPrimes

end Bsd389a1
