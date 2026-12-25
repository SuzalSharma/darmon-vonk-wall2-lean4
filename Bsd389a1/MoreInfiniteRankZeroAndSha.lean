import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Bsd389a1.ExactRankThreeE1254
import Bsd389a1.ExactRankTwoMoreCurves
import Bsd389a1.ExactRankOneMorePrimes
import Bsd389a1.MoreInfiniteNonCongruentFamilies
import Bsd389a1.SelmerGroupAndSha

/-!
# Two New Infinite 2-Prime Non-Congruent Families & 2-Isogeny Sha Triviality

Proves (with zero Legendre-symbol hypotheses):
1. Infinite Family A (`n = p * q`, distinct primes `p ≡ q ≡ 3 (mod 8)`):
   - `mwRank_mul_primes_mod_eight_eq_three`
   - `not_isCongruentNumber_mul_primes_mod_eight_eq_three`
   - `twoIsogenyShaBound_mul_primes_mod_eight_eq_three`
2. Infinite Family B (`n = 2 * p * q`, distinct primes `p ≡ q ≡ 5 (mod 8)`):
   - `mwRank_two_mul_primes_mod_eight_eq_five`
   - `not_isCongruentNumber_two_mul_primes_mod_eight_eq_five`
   - `twoIsogenyShaBound_two_mul_primes_mod_eight_eq_five`
3. 2-isogeny Sha triviality for the 4 rank-1 primes from Task 34:
   - `twoIsogenyShaBound_13_eq_one`, `twoIsogenyShaBound_23_eq_one`,
     `twoIsogenyShaBound_29_eq_one`, `twoIsogenyShaBound_31_eq_one`
-/

namespace Bsd389a1

open WeierstrassCurve

section SharedHelpers

private lemma mul_zmod2_eq_or_ne (a b : Multiplicative (ZMod 2)) (hne : a ≠ b) :
    (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) := by
  revert a b hne
  decide

private lemma padicParity_eq_iff_even_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : ℚ} (hx : x ≠ 0) :
    padicParity p (QuotientGroup.mk (Units.mk0 x hx)) =
      padicParity q (QuotientGroup.mk (Units.mk0 x hx)) ↔
      (Even (padicValRat p x) ↔ Even (padicValRat q x)) := by
  constructor
  · intro heq
    have h1 := padicParity_mk_eq_one_iff hp (Units.mk0 x hx)
    have h2 := padicParity_mk_eq_one_iff hq (Units.mk0 x hx)
    rw [Units.val_mk0] at h1 h2
    rw [← h1, ← h2, heq]
  · intro hev
    by_contra hne
    rcases mul_zmod2_eq_or_ne _ _ hne with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
    · apply hq1
      rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
      exact hev.mp (by rw [← Units.val_mk0 hx, ← padicParity_mk_eq_one_iff hp]; exact hp1)
    · apply hp1
      rw [padicParity_mk_eq_one_iff hp, Units.val_mk0]
      exact hev.mpr (by rw [← Units.val_mk0 hx, ← padicParity_mk_eq_one_iff hq]; exact hq1)

lemma primary_signed_sqClass_int_equation
    {n : ℤ} {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (hsf_prod : Squarefree (∏ r ∈ S, r))
    (hprod_dvd : ((∏ r ∈ S, r : ℕ) : ℤ) ∣ n ^ 2)
    {x y : ℚ} (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x)
    (hsupp : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r x)) :
    ∃ (s : ℤ) (d c : ℕ), (s = 1 ∨ s = -1) ∧ 0 < d ∧ d ∣ (∏ r ∈ S, r) ∧
      (d : ℤ) * (c : ℤ) = n ^ 2 ∧
      (∀ r : ℕ, r.Prime → (r ∣ d ↔ ¬ Even (padicValRat r x))) ∧
      ∃ W U V : ℤ, IsCoprime U V ∧ W ^ 2 = s * (d : ℤ) * U ^ 4 - s * (c : ℤ) * V ^ 4 := by
  have hx_abs0 : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hsupp_abs : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r |x|) := by
    intro r hr hrS
    have h1 := hsupp r hr hrS
    rcases le_or_gt 0 x with hx_ge | hx_lt
    · rwa [abs_of_nonneg hx_ge]
    · rwa [abs_of_neg hx_lt, padicValRat.neg]
  have hdiv_even : ∀ r : ℕ, r.Prime →
      Even (padicValRat r (|x| / (oddSupportProd S |x| : ℚ))) := by
    intro r hr
    have : Fact r.Prime := ⟨hr⟩
    have hd_pos0 : 0 < oddSupportProd S |x| := oddSupportProd_pos hS |x|
    rw [padicValRat.div hx_abs0 (by exact_mod_cast hd_pos0.ne')]
    by_cases hrS : r ∈ S
    · by_cases hev : Even (padicValRat r |x|)
      · have hr_ndvd : ¬ (r : ℤ) ∣ (oddSupportProd S |x| : ℤ) := fun hd =>
          ((prime_dvd_oddSupportProd_iff hS |x| hr).mp (Int.ofNat_dvd.mp hd)).2 hev
        have hvr : padicValRat r (oddSupportProd S |x| : ℚ) = 0 := by
          simpa using padicValRat_int_zero_of_not_dvd' hr hr_ndvd
        rw [hvr, sub_zero]
        exact hev
      · have hr_dvd : r ∣ oddSupportProd S |x| :=
          (prime_dvd_oddSupportProd_iff hS |x| hr).mpr ⟨hrS, hev⟩
        obtain ⟨m, hm⟩ := hr_dvd
        have hm_pos : 0 < m := by
          by_contra hm0; have hm0' : m = 0 := by omega
          rw [hm0', mul_zero] at hm; omega
        have hr_ndvd_m : ¬ (r : ℤ) ∣ (m : ℤ) := fun hmZ => by
          have hr2 : r * r ∣ ∏ t ∈ S, t :=
            dvd_trans (by rw [hm]; exact mul_dvd_mul_left r (Int.ofNat_dvd.mp hmZ))
              (oddSupportProd_dvd_prod S |x|)
          exact hr.ne_one (Nat.isUnit_iff.mp (hsf_prod r hr2))
        have hvd : padicValRat r (oddSupportProd S |x| : ℚ) = 1 := by
          rw [hm, Nat.cast_mul,
              padicValRat.mul (by exact_mod_cast hr.ne_zero) (by exact_mod_cast hm_pos.ne'),
              padicValRat_prime_self' hr,
              show padicValRat r (m : ℚ) = 0 from by
                simpa using padicValRat_int_zero_of_not_dvd' hr hr_ndvd_m,
              add_zero]
        rw [hvd]
        obtain ⟨k, hk⟩ : Odd (padicValRat r |x|) := Int.not_even_iff_odd.mp hev
        exact ⟨k, by omega⟩
    · have hvr : padicValRat r (oddSupportProd S |x| : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hr (fun (hd : (r : ℤ) ∣ (oddSupportProd S |x| : ℤ)) =>
          hrS ((prime_dvd_oddSupportProd_iff hS |x| hr).mp (Int.ofNat_dvd.mp hd)).1)
      rw [hvr, sub_zero]
      exact hsupp_abs r hr hrS
  let d : ℕ := oddSupportProd S |x|
  have hd_pos : 0 < d := oddSupportProd_pos hS |x|
  have hd_dvd : d ∣ ∏ r ∈ S, r := oddSupportProd_dvd_prod S |x|
  have hpos_div : 0 < |x| / (d : ℚ) := div_pos (abs_pos.mpr hx) (by exact_mod_cast hd_pos)
  have hmk1 : QuotientGroup.mk (Units.mk0 (|x| / (d : ℚ)) hpos_div.ne') = (1 : SqClass) :=
    sqClass_eq_one_of_pos_even' hpos_div hdiv_even
  obtain ⟨r, hr0, hr_eq⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk1
  rw [Units.val_mk0, Units.val_one, one_mul] at hr_eq
  have habs_eq : |x| = (d : ℚ) * r ^ 2 := by
    rw [← hr_eq]
    field_simp [show (d : ℚ) ≠ 0 by exact_mod_cast hd_pos.ne']
  have hsf_d : Squarefree d := hsf_prod.squarefree_of_dvd hd_dvd
  have hd_iff : ∀ t : ℕ, t.Prime → (t ∣ d ↔ ¬ Even (padicValRat t x)) := by
    intro t ht
    have : Fact t.Prime := ⟨ht⟩
    have hv_abs : padicValRat t |x| = padicValRat t x := by
      rcases le_or_gt 0 x with hx_ge | hx_lt
      · rw [abs_of_nonneg hx_ge]
      · rw [abs_of_neg hx_lt, padicValRat.neg]
    have hv : padicValRat t x = padicValRat t (d : ℚ) + 2 * padicValRat t r := by
      rw [← hv_abs, habs_eq, padicValRat.mul (by exact_mod_cast hd_pos.ne') (pow_ne_zero 2 hr0),
          padicValRat.pow]
      push_cast; rfl
    constructor
    · intro htd
      obtain ⟨m, hm⟩ := htd
      have htm : ¬ (t : ℤ) ∣ (m : ℤ) := fun hmZ =>
        ht.ne_one (Nat.isUnit_iff.mp (hsf_d t (by rw [hm]; exact mul_dvd_mul_left t (Int.ofNat_dvd.mp hmZ))))
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm; omega
      have hvd : padicValRat t (d : ℚ) = 1 := by
        rw [hm, Nat.cast_mul, padicValRat.mul (by exact_mod_cast ht.ne_zero) (by exact_mod_cast hm_pos.ne'),
            padicValRat_prime_self' ht,
            show padicValRat t (m : ℚ) = 0 from by simpa using padicValRat_int_zero_of_not_dvd' ht htm,
            add_zero]
      rw [hv, hvd]
      intro ⟨k, hk⟩; omega
    · intro hnot_even
      by_contra hntd
      have hvd : padicValRat t (d : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' ht (fun (hdZ : (t : ℤ) ∣ (d : ℤ)) => hntd (Int.natCast_dvd.mp hdZ))
      rw [hv, hvd, zero_add] at hnot_even
      exact hnot_even ⟨padicValRat t r, two_mul _⟩
  have hd_dvd_n2 : (d : ℤ) ∣ n ^ 2 := dvd_trans (Int.ofNat_dvd.mpr hd_dvd) hprod_dvd
  have hc_nonneg : 0 ≤ n ^ 2 / (d : ℤ) := Int.ediv_nonneg (sq_nonneg n) (by exact_mod_cast hd_pos.le)
  let c : ℕ := (n ^ 2 / (d : ℤ)).natAbs
  have hdc : (d : ℤ) * (c : ℤ) = n ^ 2 := by
    have hc_eq : (c : ℤ) = n ^ 2 / (d : ℤ) := Int.natAbs_of_nonneg hc_nonneg
    rw [hc_eq]
    exact Int.mul_ediv_cancel' hd_dvd_n2
  have hd_dvd_sq : ∀ k : ℤ, (d : ℤ) ∣ k ^ 2 → (d : ℤ) ∣ k :=
    oddSupportProd_int_dvd_of_dvd_sq S hS |x|
  rcases le_or_gt 0 x with hx_ge | hx_lt
  · have hx_eq : x = (d : ℚ) * r ^ 2 := by rwa [abs_of_nonneg hx_ge] at habs_eq
    have hdc' : (d : ℤ) * (-(c : ℤ)) = -(n ^ 2) := by linear_combination -hdc
    obtain ⟨W, U, V, hcop, heq⟩ :=
      primary_sqClass_int_equation (n := n) (d := (d : ℤ)) (c := -(c : ℤ))
        (by exact_mod_cast hd_pos.ne') hdc' hd_dvd_sq hx hcurve hr0 hx_eq
    exact ⟨1, d, c, Or.inl rfl, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, by linear_combination heq⟩
  · have hx_eq : x = ((-(d : ℤ) : ℤ) : ℚ) * r ^ 2 := by
      have : -x = (d : ℚ) * r ^ 2 := by rwa [abs_of_neg hx_lt] at habs_eq
      push_cast; linarith
    have hdc' : (-(d : ℤ)) * (c : ℤ) = -(n ^ 2) := by linear_combination -hdc
    have hnd_dvd_sq : ∀ k : ℤ, (-(d : ℤ)) ∣ k ^ 2 → (-(d : ℤ)) ∣ k := by
      intro k hk
      exact neg_dvd.mpr (hd_dvd_sq k (neg_dvd.mp hk))
    obtain ⟨W, U, V, hcop, heq⟩ :=
      primary_sqClass_int_equation (n := n) (d := -(d : ℤ)) (c := (c : ℤ))
        (neg_ne_zero.mpr (by exact_mod_cast hd_pos.ne')) hdc' hnd_dvd_sq hx hcurve hr0 hx_eq
    exact ⟨-1, d, c, Or.inr rfl, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, by linear_combination heq⟩

private lemma all_two_torsion_of_mwRank_eq_zero {n : ℕ} (hn : n ≠ 0) (hrank : mwRank n = 0) :
    ¬ IsCongruentNumber n := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have : Module.Finite ℤ ((En (n : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil n hn_pos.ne')
  have hfin : ∀ P : (En (n : ℚ)).toAffine.Point, ∃ m : ℤ, m ≠ 0 ∧ m • P = 0 :=
    Module.finrank_eq_zero_iff.mp hrank
  have hall : ∀ P : (En (n : ℚ)).toAffine.Point, P + P = 0 := by
    intro P
    obtain ⟨m, hm0, hmP⟩ := hfin P
    have htor : P ∈ AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point) := by
      rw [AddCommGroup.mem_torsion]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m.natAbs, Int.natAbs_pos.mpr hm0, by
        rcases Int.natAbs_eq m with hpos | hneg
        · have h1 : (m.natAbs : ℤ) • P = 0 := by rw [← hpos]; exact hmP
          simpa using h1
        · have h1 : -((m.natAbs : ℤ) • P) = 0 := by rw [← neg_smul, ← hneg]; exact hmP
          have h2 : (m.natAbs : ℤ) • P = 0 := neg_eq_zero.mp h1
          simpa using h2⟩
    exact En_torsion_eq_two_torsion hn P htor
  rw [congruent_iff_exists_non_two_torsion n hn_pos]
  rintro ⟨P, hP⟩
  exact hP (hall P)

lemma zmod_sq_eq_zero_of_non_square {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (hnot : ¬ IsSquare a) (x y : ZMod p) (hxy : x ^ 2 = a * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; rw [zero_pow two_ne_zero, mul_zero] at hxy
    exact ⟨mul_self_eq_zero.mp (by linear_combination hxy : x * x = 0), rfl⟩
  · exfalso; apply hnot; refine ⟨x * y⁻¹, ?_⟩
    calc a = (a * y ^ 2) * (y ^ 2)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy), mul_one]
      _ = x ^ 2 * (y ^ 2)⁻¹ := by rw [← hxy]
      _ = (x * y⁻¹) * (x * y⁻¹) := by ring

private lemma zmod_nonsquare_mul {K : Type*} [Field K] {a b : K}
    (ha0 : a ≠ 0) (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  intro ⟨z, hz⟩
  apply hb
  obtain ⟨u, hu⟩ := ha
  by_cases hu0 : u = 0
  · exfalso; apply ha0; rw [hu, hu0, mul_zero]
  · refine ⟨z * u⁻¹, ?_⟩
    calc b = (a * b) * a⁻¹ := by
          have ha0 : a ≠ 0 := by rw [hu]; exact mul_ne_zero hu0 hu0
          rw [mul_comm a b, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      _ = (z * z) * (u * u)⁻¹ := by rw [← hz, ← hu]
      _ = (z * u⁻¹) * (z * u⁻¹) := by ring

end SharedHelpers

section InfiniteFamilyPQ3Mod8

private lemma no_primitive_sol_dual_d2_pq_mod8_eq_3
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp8 : p % 8 = 3)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * U ^ 4 + 2 * ((p : ℤ) * (q : ℤ)) ^ 2 * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hp_ne2 : p ≠ 2 := by omega
  have h2W : (2 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + ((p : ℤ) * (q : ℤ)) ^ 2 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp2Z.dvd_of_dvd_pow h2W
  have heq1 : U ^ 4 + (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * V ^ 4 = 2 * W₁ ^ 2 := by linarith
  have : Fact p.Prime := ⟨hp⟩
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
  have hz1 := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz1; rw [ZMod.natCast_self] at hz1
  simp only [zero_pow two_ne_zero, zero_mul, add_zero] at hz1
  have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq2 ((U : ZMod p) ^ 2) (W₁ : ZMod p)
    (by linear_combination hz1)
  have hU0 : (U : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol1.1 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpW1 : (p : ℤ) ∣ W₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd W₁ p).mp hsol1.2
  obtain ⟨U₁, rfl⟩ := id hpU
  obtain ⟨W₂, rfl⟩ := id hpW1
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq2 : (p : ℤ) ^ 2 * U₁ ^ 4 + (q : ℤ) ^ 2 * V ^ 4 = 2 * W₂ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0); linear_combination heq1
  have hz2 := congrArg (Int.cast : ℤ → ZMod p) heq2
  push_cast at hz2; rw [ZMod.natCast_self] at hz2
  simp only [zero_pow two_ne_zero, zero_mul, zero_add] at hz2
  have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq2 ((q : ZMod p) * (V : ZMod p) ^ 2) (W₂ : ZMod p)
    (by linear_combination hz2)
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
  have hV20 : (V : ZMod p) ^ 2 = 0 := (mul_eq_zero.mp hsol2.1).resolve_left hq_ne0
  have hV0 : (V : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hV20 : (V : ZMod p) * (V : ZMod p) = 0)
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma alphaDualHom_pq_mod_eight_eq_three_apply_zero
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (Q : (EnDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) :
    alphaDualHom (by exact_mod_cast (mul_pos hp.pos hq.pos).ne' :
      (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0) Q = 0 := by
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have hpqZ0 : ((p : ℤ) * (q : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
  have hpqQ0 : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
  let S : Finset ℕ := {2, p, q}
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> [exact Nat.prime_two; exact hp; exact hq]
  have hsupp : ∀ Q' : (EnDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
      ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q')) := by
    intro Q' r hr hrS
    have hmem := alphaDualHom_mem_Q_S_2 (n := (p : ℤ) * (q : ℤ)) hpqZ0 Q'
    have hr_sup : r ∉ supportPrimes ((p : ℤ) * (q : ℤ)) := by
      intro hs; apply hrS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : r ∣ 2 * (p * q) := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using hs.2.1
      rcases hr.dvd_mul.mp hdvd with h2d | hpd
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2d]; simp [S]
      · rcases hr.dvd_mul.mp hpd with hpd' | hqd'
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hpd']; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hqd']; simp [S]
    have hpar := hmem r hr hr_sup
    change padicParity r (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := (p : ℤ) * (q : ℤ)) hpqZ0 S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd : d ∣ 2 * (p * q) := by
    have h1 := oddSupportProd_dvd_prod S (alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)
    have hprod : ∏ x ∈ S, x = 2 * (p * q) := by
      rw [Finset.prod_insert (by simp [hp_ne2.symm, hq_ne2.symm]), Finset.prod_pair hpq]
    rwa [hprod] at h1
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q :=
      alphaDual_pos (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) hpqQ0 Q
    have hall : ∀ r' : ℕ, r'.Prime →
        Even (padicValRat r' (alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)) := by
      intro r' hr'
      have ha_r : alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q = r ^ 2 := by
        have h1 : alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q = (d : ℚ) * r ^ 2 := ha_eq
        rw [h1, hd1]; simp
      rw [ha_r]; have : Fact r'.Prime := ⟨hr'⟩; rw [padicValRat.pow]; push_cast
      exact ⟨padicValRat r' r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk
      (Units.mk0 (alphaDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q) _)) = 0
    rw [sqClass_eq_one_of_pos_even' hpos (by simpa using hall)]; rfl
  · exfalso
    have hsqfree_2pq : Squarefree (2 * (p * q)) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro t ht ht2
      have ht_dvd : t ∣ 2 * (p * q) := dvd_trans (dvd_mul_right t t) ht2
      rcases ht.dvd_mul.mp ht_dvd with h2 | hpq_d
      · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2; subst this
        have : 4 ∣ 2 * (p * q) := ht2
        have : 2 ∣ p * q := by omega
        rcases Nat.prime_two.dvd_mul.mp this with h2p | h2q
        · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
      · rcases ht.dvd_mul.mp hpq_d with htp | htq
        · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp; subst this
          have : t * t ∣ t * (2 * q) := by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2
          have : t ∣ 2 * q := (Nat.mul_dvd_mul_iff_left ht.pos).mp this
          rcases ht.dvd_mul.mp this with h2 | hq'
          · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
          · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hq).mp hq')
        · have := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq; subst this
          have : t * t ∣ t * (2 * p) := by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2
          have : t ∣ 2 * p := (Nat.mul_dvd_mul_iff_left ht.pos).mp this
          rcases ht.dvd_mul.mp this with h2 | hp'
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
          · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hp).mp hp').symm
    have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hd1)
    obtain ⟨t, ht_prime, ht_dvd_d⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
    have hnot_one : 1 = (d : ℚ) * r ^ 2 → False := by
      intro h1
      have hlt := congrArg (padicValRat t) h1
      have : Fact t.Prime := ⟨ht_prime⟩
      obtain ⟨m, hm_eq⟩ := id ht_dvd_d
      have ht_ndvd_m : ¬ (t : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have ht2 : t * t ∣ 2 * (p * q) :=
          dvd_trans (by rw [hm_eq]; exact mul_dvd_mul_left t (Int.ofNat_dvd.mp hmZ)) hd_dvd
        exact ht_prime.ne_one (Nat.isUnit_iff.mp (hsqfree_2pq t ht2))
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [show (d : ℚ) * r ^ 2 = (t : ℚ) * ((m : ℚ) * r ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast ht_prime.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' ht_prime,
          show padicValRat t (m : ℚ) = 0 from by
            simpa using padicValRat_int_zero_of_not_dvd' ht_prime ht_ndvd_m,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt; omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 2 * (p * q) ∣ 4 * (p * q) ^ 2 by
          refine ⟨2 * (p * q), by ring⟩)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * ((p : ℤ) * (q : ℤ)) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := (p : ℤ) * (q : ℤ)) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        have hkill_r : ∀ {u v : ℕ}, u.Prime → v.Prime → u ≠ v → u % 4 = 3 →
            (u : ℤ) * (v : ℤ) = (p : ℤ) * (q : ℤ) → u ∣ d → d ∣ 2 * (u * v) → False := by
          intro u v hu hv huv hu4 huv_eq hud hd_uv
          have hudZ : (u : ℤ) ∣ (d : ℤ) := by exact_mod_cast hud
          have huZ : Prime (u : ℤ) := Nat.prime_iff_prime_int.mp hu
          obtain ⟨d₀, hd₀⟩ := hud
          have hu_ndvd_d0 : ¬ u ∣ d₀ := by
            intro hu_d0
            have hu2 : u ^ 2 ∣ 2 * (u * v) :=
              dvd_trans (by rw [hd₀, pow_two]; exact mul_dvd_mul_left u hu_d0) hd_uv
            have hu_2v : u ∣ 2 * v :=
              (Nat.mul_dvd_mul_iff_left hu.pos).mp (by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using hu2)
            rcases hu.dvd_mul.mp hu_2v with h2 | hv'
            · exact (by omega : u ≠ 2) ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp h2)
            · exact huv ((Nat.prime_dvd_prime_iff_eq hu hv).mp hv')
          have hucZ : (u : ℤ) ∣ (cN : ℤ) := by
            have hdiv : (u : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
              have hu0Z : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne_zero
              have hmul : (u : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) =
                  (u : ℤ) * ((u : ℤ) * (4 * (v : ℤ) ^ 2)) := by
                calc (u : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
                      rw [hd₀, Nat.cast_mul]; ring
                  _ = 4 * ((p : ℤ) * (q : ℤ)) ^ 2 := hdc
                  _ = 4 * ((u : ℤ) * (v : ℤ)) ^ 2 := by rw [huv_eq]
                  _ = (u : ℤ) * ((u : ℤ) * (4 * (v : ℤ) ^ 2)) := by ring
              exact ⟨4 * (v : ℤ) ^ 2, mul_left_cancel₀ hu0Z hmul⟩
            exact (huZ.dvd_or_dvd hdiv).resolve_left (fun hdZ => hu_ndvd_d0 (Int.natCast_dvd.mp hdZ))
          have hndvd_sq : ¬ (u : ℤ) ^ 2 ∣ (p : ℤ) * (q : ℤ) := by
            rw [← huv_eq]
            intro hsq
            have hsqN : u ^ 2 ∣ u * v := Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, Nat.cast_pow] using hsq)
            rw [pow_two] at hsqN
            have : u ∣ v := (Nat.mul_dvd_mul_iff_left hu.pos).mp hsqN
            exact huv ((Nat.prime_dvd_prime_iff_eq hu hv).mp this)
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hu hu4
            (by rw [← huv_eq]; exact ⟨(v : ℤ), by ring⟩) hndvd_sq hudZ hucZ hdc hcop heq
        by_cases hpd : p ∣ d
        · exact hkill_r hp hq hpq (by omega) rfl hpd hd_dvd
        · by_cases hqd : q ∣ d
          · exact hkill_r hq hp hpq.symm (by omega) (mul_comm _ _) hqd (by simpa [mul_comm] using hd_dvd)
          · have hd_dvd_2 : d ∣ 2 := by
              have hd_dvd' : d ∣ (2 * p) * q := by simpa [mul_assoc] using hd_dvd
              have h1 : d ∣ 2 * p := (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd_dvd'
              exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right h1
            have hd_eq2 : d = 2 := by have : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd_2; omega
            have hc_eq : cN = 2 * (p * q) ^ 2 := by
              apply mul_left_cancel₀ (by norm_num : 2 ≠ 0)
              calc 2 * cN = d * cN := by rw [hd_eq2]
                _ = 4 * (p * q) ^ 2 := hcN.symm
                _ = 2 * (2 * (p * q) ^ 2) := by ring
            have heq' : W ^ 2 = 2 * U ^ 4 + 2 * ((p : ℤ) * (q : ℤ)) ^ 2 * V ^ 4 := by
              rw [hd_eq2, hc_eq] at heq
              simpa [Nat.cast_mul, Nat.cast_pow] using heq
            exact no_primitive_sol_dual_d2_pq_mod8_eq_3 hp hq hpq hp8 hcop heq'

private lemma no_primitive_sol_primary_pq_mod8_eq_3
    {p q : ℕ} (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * (p : ℤ) * U ^ 4 - s * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) : False := by
  have hsq8 : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x; rw [pow_two, Int.mul_emod]
    have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> simp [h]
  have hsq16 : ∀ x : ℤ, x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨ x ^ 2 % 16 = 9 := by
    intro x; rw [pow_two, Int.mul_emod]
    have hr : x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 2 ∨ x % 16 = 3 ∨
        x % 16 = 4 ∨ x % 16 = 5 ∨ x % 16 = 6 ∨ x % 16 = 7 ∨
        x % 16 = 8 ∨ x % 16 = 9 ∨ x % 16 = 10 ∨ x % 16 = 11 ∨
        x % 16 = 12 ∨ x % 16 = 13 ∨ x % 16 = 14 ∨ x % 16 = 15 := by omega
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hfour16 : ∀ x : ℤ, x % 2 = 1 → x ^ 4 % 16 = 1 := by
    intro x hx
    have hpow : x ^ 4 % 16 = ((x ^ 2 % 16) * (x ^ 2 % 16)) % 16 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, Int.mul_emod]
    have hodd : x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
      have := hsq16 x
      have hx2 : x ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx]; norm_num
      omega
    rcases hodd with h | h <;> simp [hpow, h]
  by_cases hU2 : U % 2 = 0
  · by_cases hV2 : V % 2 = 0
    · have h2U : (2 : ℤ) ∣ U := Int.dvd_of_emod_eq_zero hU2
      have h2V : (2 : ℤ) ∣ V := Int.dvd_of_emod_eq_zero hV2
      have hunit : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' h2U h2V
      rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
    · have hV1 : V % 2 = 1 := by omega
      have hU4 : U ^ 4 % 8 = 0 := by
        obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero hU2
        rw [show (2 * u) ^ 4 = 8 * (2 * u ^ 4) by ring]; omega
      have hV4 : V ^ 4 % 8 = 1 := by have := hfour16 V hV1; omega
      have hW := hsq8 W
      have hmod := congrArg (· % 8) heq
      have hq2 : ((q : ℤ) ^ 2) % 8 = 1 := by
        rw [pow_two, Int.mul_emod, show (q : ℤ) % 8 = 3 by exact_mod_cast hq8]; norm_num
      have hp_mod : (p : ℤ) % 8 = 3 := by exact_mod_cast hp8
      rw [Int.sub_emod,
          show (s * (p : ℤ) * U ^ 4) % 8 = ((s % 8) * ((p : ℤ) % 8) * (U ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 8 =
            ((s % 8) * ((p : ℤ) % 8) * (((q : ℤ) ^ 2) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4, hq2, hp_mod] at hmod
      rcases hs with rfl | rfl <;> rcases hW with hW' | hW' | hW' <;> omega
  · have hU1 : U % 2 = 1 := by omega
    by_cases hV2 : V % 2 = 0
    · have hV4 : V ^ 4 % 8 = 0 := by
        obtain ⟨v, rfl⟩ := Int.dvd_of_emod_eq_zero hV2
        rw [show (2 * v) ^ 4 = 8 * (2 * v ^ 4) by ring]; omega
      have hU4 : U ^ 4 % 8 = 1 := by have := hfour16 U hU1; omega
      have hW := hsq8 W
      have hmod := congrArg (· % 8) heq
      have hp_mod : (p : ℤ) % 8 = 3 := by exact_mod_cast hp8
      rw [Int.sub_emod,
          show (s * (p : ℤ) * U ^ 4) % 8 = ((s % 8) * ((p : ℤ) % 8) * (U ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 8 =
            ((s % 8) * ((p : ℤ) % 8) * (((q : ℤ) ^ 2) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4, hp_mod] at hmod
      rcases hs with rfl | rfl <;> rcases hW with hW' | hW' | hW' <;> omega
    · have hV1 : V % 2 = 1 := by omega
      have hU4 : U ^ 4 % 16 = 1 := hfour16 U hU1
      have hV4 : V ^ 4 % 16 = 1 := hfour16 V hV1
      have hq2 : ((q : ℤ) ^ 2) % 16 = 9 := by
        rw [pow_two, Int.mul_emod]
        have hq16 : (q : ℤ) % 16 = 3 ∨ (q : ℤ) % 16 = 11 := by have : q % 8 = 3 := hq8; omega
        rcases hq16 with h | h <;> simp [h]
      have hp16 : (p : ℤ) % 16 = 3 ∨ (p : ℤ) % 16 = 11 := by have : p % 8 = 3 := hp8; omega
      have hW := hsq16 W
      have hmod := congrArg (· % 16) heq
      rw [Int.sub_emod,
          show (s * (p : ℤ) * U ^ 4) % 16 = ((s % 16) * ((p : ℤ) % 16) * (U ^ 4 % 16)) % 16 by
            simp only [Int.mul_emod, Int.emod_emod],
          show (s * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 16 =
            ((s % 16) * ((p : ℤ) % 16) * (((q : ℤ) ^ 2) % 16) * (V ^ 4 % 16)) % 16 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU4, hV4, hq2] at hmod
      rcases hs with rfl | rfl <;> rcases hp16 with hp' | hp' <;>
        rcases hW with hW' | hW' | hW' | hW' <;> simp only [hp'] at hmod <;> omega

private lemma card_range_alphaHom_pq_mod_eight_eq_three_le_four
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) :
    Nat.card (Set.range (alphaHom
      (by exact_mod_cast (mul_pos hp.pos hq.pos).ne' :
        (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 4 := by
  let hnZ : (p : ℤ) * (q : ℤ) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
  let hnQ : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
  let S : Finset ℕ := {p, q}
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> [exact hp; exact hq]
  have hprod : ∏ r ∈ S, r = p * q := Finset.prod_pair hpq
  have hsf_pq : Squarefree (p * q) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro t ht ht2
    have htd : t ∣ p * q := dvd_trans (dvd_mul_right t t) ht2
    rcases ht.dvd_mul.mp htd with htp | htq
    · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp; subst this
      have : t ∣ q := (Nat.mul_dvd_mul_iff_left ht.pos).mp (by simpa [pow_two] using ht2)
      exact hpq ((Nat.prime_dvd_prime_iff_eq ht hq).mp this)
    · have := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq; subst this
      have : t ∣ p := (Nat.mul_dvd_mul_iff_left ht.pos).mp (by simpa [pow_two, mul_comm] using ht2)
      exact hpq ((Nat.prime_dvd_prime_iff_eq ht hp).mp this).symm
  have hpar_eq : ∀ P : (En (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
      padicParity p (alphaHom hnQ P).toMul = padicParity q (alphaHom hnQ P).toMul := by
    intro P
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          map_zero]
      rw [show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl]
      simp only [map_one]
    · by_cases hx : x = 0
      · subst hx
        change padicParity p (QuotientGroup.mk _) = padicParity q (QuotientGroup.mk _)
        have hax : Units.mk0 (alpha (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) (.some 0 y hns))
            (alpha_ne_zero _ _) = Units.mk0 (-1 : ℚ) (by norm_num) := by
          ext; exact alpha_some_zero _ y hns
        rw [hax, (padicParity_eq_iff_even_iff hp hq (by norm_num)).mpr (by
          simp [padicValRat.neg, padicValRat.one])]
      · by_contra hne
        have hsupp : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r x) := by
          intro r hr hrS
          have hr_ndvd : ¬ (r : ℤ) ∣ (p : ℤ) * (q : ℤ) := by
            intro hd; apply hrS
            have hdN : r ∣ p * q := Int.natCast_dvd.mp (by simpa [Nat.cast_mul] using hd)
            rcases hr.dvd_mul.mp hdN with htp | htq
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp htp]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp htq]; simp [S]
          exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
            ((En_equation_iff (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) x y).mp hns.1)
        obtain ⟨s, d, c, hs, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, heq⟩ :=
          primary_signed_sqClass_int_equation hS (by rw [hprod]; exact hsf_pq)
            (by rw [hprod]; exact ⟨(p : ℤ) * (q : ℤ), by push_cast; ring⟩)
            hx ((En_equation_iff _ x y).mp hns.1) hsupp
        rw [hprod] at hd_dvd
        have hax : Units.mk0 (alpha (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) (.some x y hns))
            (alpha_ne_zero _ _) = Units.mk0 x hx := by ext; exact alpha_some_ne_zero hx hns
        have hne' : ¬ (Even (padicValRat p x) ↔ Even (padicValRat q x)) := by
          intro hev; apply hne
          change padicParity p (QuotientGroup.mk _) = padicParity q (QuotientGroup.mk _)
          rw [hax]
          exact (padicParity_eq_iff_even_iff hp hq hx).mpr hev
        have hd_cases : (p ∣ d ∧ ¬ q ∣ d) ∨ (¬ p ∣ d ∧ q ∣ d) := by
          rw [hd_iff p hp, hd_iff q hq]
          tauto
        rcases hd_cases with ⟨hpd, hnqd⟩ | ⟨hnpd, hqd⟩
        · have hd_eq_p : d = p := by
            have : d ∣ p := (hq.coprime_iff_not_dvd.mpr hnqd).symm.dvd_of_dvd_mul_right hd_dvd
            exact (hp.eq_one_or_self_of_dvd d this).resolve_left (fun hd1 => by rw [hd1] at hpd; exact hp.not_dvd_one hpd)
          have hc_eq : c = p * q ^ 2 := by
            apply mul_left_cancel₀ hp.ne_zero
            have hdcN : d * c = (p * q) ^ 2 := by exact_mod_cast hdc
            calc p * c = d * c := by rw [hd_eq_p]
              _ = (p * q) ^ 2 := hdcN
              _ = p * (p * q ^ 2) := by ring
          rw [hd_eq_p, hc_eq] at heq
          exact no_primitive_sol_primary_pq_mod8_eq_3 hp8 hq8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · have hd_eq_q : d = q := by
            have : d ∣ q := (hp.coprime_iff_not_dvd.mpr hnpd).symm.dvd_of_dvd_mul_left hd_dvd
            exact (hq.eq_one_or_self_of_dvd d this).resolve_left (fun hd1 => by rw [hd1] at hqd; exact hq.not_dvd_one hqd)
          have hc_eq : c = q * p ^ 2 := by
            apply mul_left_cancel₀ hq.ne_zero
            have hdcN : d * c = (p * q) ^ 2 := by exact_mod_cast hdc
            calc q * c = d * c := by rw [hd_eq_q]
              _ = (p * q) ^ 2 := hdcN
              _ = q * (q * p ^ 2) := by ring
          rw [hd_eq_q, hc_eq] at heq
          exact no_primitive_sol_primary_pq_mod8_eq_3 hq8 hp8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaHom hnQ) → Bool × Multiplicative (ZMod 2) :=
    fun y => (decide (0 < (u y : ℚ)), padicParity p (QuotientGroup.mk (u y)))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h
    have hparp : padicParity p (QuotientGroup.mk (u y₁)) =
        padicParity p (QuotientGroup.mk (u y₂)) := congrArg Prod.snd h
    have hparq : padicParity q (QuotientGroup.mk (u y₁)) =
        padicParity q (QuotientGroup.mk (u y₂)) := by
      obtain ⟨P₁, hP₁⟩ := y₁.2
      obtain ⟨P₂, hP₂⟩ := y₂.2
      rw [hu y₁, ← hP₁, ← hpar_eq P₁, hP₁, ← hu y₁, hparp, hu y₂, ← hP₂, hpar_eq P₂, hP₂, ← hu y₂]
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
    have hv_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (v : ℚ)) := by
      intro r hr
      rw [← padicParity_mk_eq_one_iff hr]
      have hmul : padicParity r (QuotientGroup.mk v) =
          (padicParity r (QuotientGroup.mk (u y₁)))⁻¹ * padicParity r (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [hmul]
      by_cases hrp : r = p
      · subst hrp; rw [hparp, inv_mul_cancel]
      · by_cases hrq : r = q
        · subst hrq; rw [hparq, inv_mul_cancel]
        · obtain ⟨P₁, hP₁⟩ := y₁.2
          obtain ⟨P₂, hP₂⟩ := y₂.2
          have hr_ndvd : ¬ (r : ℤ) ∣ (p : ℤ) * (q : ℤ) := by
            intro hd
            have hdN : r ∣ p * q := Int.natCast_dvd.mp (by simpa [Nat.cast_mul] using hd)
            rcases hr.dvd_mul.mp hdN with htp | htq
            · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp htp)
            · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp htq)
          have hpar_P : ∀ P : (En (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
              padicParity r (alphaHom hnQ P).toMul = 1 := by
            intro P
            change padicParity r (QuotientGroup.mk _) = 1
            rw [padicParity_mk_eq_one_iff hr, Units.val_mk0]
            rcases P with _ | ⟨x, y, hns⟩
            · rw [show (Affine.Point.zero : (En (((p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
                  alpha_zero]; simp
            · by_cases hx : x = 0
              · subst hx; rw [alpha_some_zero]; simp
              · rw [alpha_some_ne_zero hx]
                exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
                  ((En_equation_iff _ x y).mp hns.1)
          rw [hu y₁, ← hP₁, hpar_P P₁, hu y₂, ← hP₂, hpar_P P₂, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq_u : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    apply Subtype.ext; apply Additive.toMul.injective
    rw [← hu y₁, ← hu y₂, heq_u]
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcardB : Nat.card (Bool × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, hcardM]
  exact hle.trans_eq hcardB

/-- **Infinite 2-Prime Rank-0 Family A**: for distinct primes `p ≡ q ≡ 3 (mod 8)`, `mwRank (p * q) = 0`. -/
theorem mwRank_mul_primes_mod_eight_eq_three
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) : mwRank (p * q) = 0 := by
  have hpq0 : (p : ℤ) * (q : ℤ) ≠ 0 := by exact_mod_cast (mul_pos hp.pos hq.pos).ne'
  have h1 := card_range_alphaHom_pq_mod_eight_eq_three_le_four hp hq hpq hp8 hq8
  have h2 : Nat.card (Set.range (alphaDualHom
      (by exact_mod_cast hpq0 : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom
        (by exact_mod_cast hpq0 : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext
        ((alphaDualHom_pq_mod_eight_eq_three_apply_zero hp hq hpq hp8 hq8 Q₁).trans
         (alphaDualHom_pq_mod_eight_eq_three_apply_zero hp hq hpq hp8 hq8 Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank (p * q) ≤ 4 := by
    calc 4 * 2 ^ mwRank (p * q)
        ≤ Nat.card (Set.range (alphaHom (by exact_mod_cast hpq0 : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by exact_mod_cast hpq0 : (((p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le ((p : ℤ) * (q : ℤ)) hpq0
      _ ≤ 4 * 1 := Nat.mul_le_mul h1 h2
      _ = 4 := by norm_num
  have hpow : 2 ^ mwRank (p * q) ≤ 1 := by omega
  by_contra hne
  have h2le : 2 ≤ 2 ^ mwRank (p * q) := Nat.le_self_pow hne 2
  omega

/-- No product `p * q` of distinct primes `p ≡ q ≡ 3 (mod 8)` is a congruent number. -/
theorem not_isCongruentNumber_mul_primes_mod_eight_eq_three
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) : ¬ IsCongruentNumber (p * q) := by
  apply all_two_torsion_of_mwRank_eq_zero (mul_pos hp.pos hq.pos).ne'
  simpa [Nat.cast_mul] using mwRank_mul_primes_mod_eight_eq_three hp hq hpq hp8 hq8

theorem twoIsogenyShaBound_mul_primes_mod_eight_eq_three
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) : twoIsogenyShaBound (p * q) 4 1 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt
    (by rw [mwRank_mul_primes_mod_eight_eq_three hp hq hpq hp8 hq8]; norm_num)
    (by rw [mwRank_mul_primes_mod_eight_eq_three hp hq hpq hp8 hq8]; norm_num)

end InfiniteFamilyPQ3Mod8

section InfiniteFamily2PQ5Mod8

private lemma no_primitive_sol_dual_p_2pq_mod8_eq_5
    {p q : ℕ} (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (p : ℤ) * U ^ 4 + 16 * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) : False := by
  have hsq8 : ∀ x : ℤ, x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    intro x; rw [pow_two, Int.mul_emod]
    have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> simp [h]
  have hfour8 : ∀ x : ℤ, x % 2 = 1 → x ^ 4 % 8 = 1 := by
    intro x hx
    have : x ^ 2 % 8 = 1 := by
      have := hsq8 x
      have hx2 : x ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx]; norm_num
      omega
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, Int.mul_emod, this]; norm_num
  by_cases hU2 : U % 2 = 1
  · have hU4 : U ^ 4 % 8 = 1 := hfour8 U hU2
    have hW := hsq8 W
    have hmod := congrArg (· % 8) heq
    have hp_mod : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
    rw [Int.add_emod,
        show ((p : ℤ) * U ^ 4) % 8 = (((p : ℤ) % 8) * (U ^ 4 % 8)) % 8 by
          simp only [Int.mul_emod, Int.emod_emod],
        show (16 * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 8 = 0 from by
          rw [show 16 * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4 = 8 * (2 * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) by ring]; omega,
        hU4, hp_mod] at hmod
    rcases hW with hW' | hW' | hW' <;> omega
  · have hU0 : U % 2 = 0 := by omega
    obtain ⟨U₁, rfl⟩ := Int.dvd_of_emod_eq_zero hU0
    have hV1 : V % 2 = 1 := by
      by_contra hV
      have hV0 : V % 2 = 0 := by omega
      have hunit : IsUnit (2 : ℤ) :=
        hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ (Int.dvd_of_emod_eq_zero hV0)
      rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
    have h16W : (16 : ℤ) ∣ W ^ 2 :=
      ⟨(p : ℤ) * U₁ ^ 4 + (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4, by linear_combination heq⟩
    have h4W : (4 : ℤ) ∣ W := by
      have h2W : (2 : ℤ) ∣ W :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
          (dvd_trans ⟨8, by norm_num⟩ h16W)
      obtain ⟨W₀, rfl⟩ := h2W
      have h4W0 : (4 : ℤ) ∣ W₀ ^ 2 := by
        obtain ⟨k, hk⟩ := h16W
        exact ⟨k, by linarith⟩
      have h2W0 : (2 : ℤ) ∣ W₀ :=
        (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow
          (dvd_trans ⟨2, by norm_num⟩ h4W0)
      obtain ⟨W₁, rfl⟩ := h2W0
      exact ⟨W₁, by ring⟩
    obtain ⟨W₁, rfl⟩ := h4W
    have heq1 : W₁ ^ 2 = (p : ℤ) * U₁ ^ 4 + (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4 := by linarith
    have hV4 : V ^ 4 % 8 = 1 := hfour8 V hV1
    have hq2 : ((q : ℤ) ^ 2) % 8 = 1 := by
      rw [pow_two, Int.mul_emod, show (q : ℤ) % 8 = 5 by exact_mod_cast hq8]; norm_num
    have hp_mod : (p : ℤ) % 8 = 5 := by exact_mod_cast hp8
    have hW1 := hsq8 W₁
    have hmod := congrArg (· % 8) heq1
    by_cases hU1 : U₁ % 2 = 0
    · have hU14 : U₁ ^ 4 % 8 = 0 := by
        obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero hU1
        rw [show (2 * u) ^ 4 = 8 * (2 * u ^ 4) by ring]; omega
      rw [Int.add_emod,
          show ((p : ℤ) * U₁ ^ 4) % 8 = (((p : ℤ) % 8) * (U₁ ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show ((p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 8 =
            (((p : ℤ) % 8) * (((q : ℤ) ^ 2) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU14, hV4, hq2, hp_mod] at hmod
      rcases hW1 with hW' | hW' | hW' <;> omega
    · have hU14 : U₁ ^ 4 % 8 = 1 := hfour8 U₁ (by omega)
      rw [Int.add_emod,
          show ((p : ℤ) * U₁ ^ 4) % 8 = (((p : ℤ) % 8) * (U₁ ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          show ((p : ℤ) * (q : ℤ) ^ 2 * V ^ 4) % 8 =
            (((p : ℤ) % 8) * (((q : ℤ) ^ 2) % 8) * (V ^ 4 % 8)) % 8 by
            simp only [Int.mul_emod, Int.emod_emod],
          hU14, hV4, hq2, hp_mod] at hmod
      rcases hW1 with hW' | hW' | hW' <;> omega

private lemma no_primitive_sol_dual_pq_2pq_mod8_eq_5
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp8 : p % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = (p : ℤ) * (q : ℤ) * U ^ 4 + 16 * (p : ℤ) * (q : ℤ) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpW2 : (p : ℤ) ∣ W ^ 2 := ⟨(q : ℤ) * U ^ 4 + 16 * (q : ℤ) * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq1 : (p : ℤ) * W₁ ^ 2 = (q : ℤ) * (U ^ 4 + 16 * V ^ 4) := by
    apply mul_left_cancel₀ hp0; linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz; rw [ZMod.natCast_self, zero_mul] at hz
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
  have hfour : (U : ZMod p) ^ 4 + (2 * (V : ZMod p)) ^ 4 = 0 := by
    have hmul : (q : ZMod p) * ((U : ZMod p) ^ 4 + (2 * (V : ZMod p)) ^ 4) = 0 := by
      linear_combination -hz
    exact (mul_eq_zero.mp hmul).resolve_left hq_ne0
  have h2V0 : 2 * (V : ZMod p) = 0 := by
    by_contra hne
    apply no_fourth_power_eq_neg_one_mod_prime_mod_eight_eq_five p hp hp8
      ((U : ZMod p) * (2 * (V : ZMod p))⁻¹)
    have h4ne : (2 * (V : ZMod p)) ^ 4 ≠ 0 := pow_ne_zero 4 hne
    calc ((U : ZMod p) * (2 * (V : ZMod p))⁻¹) ^ 4
        = (U : ZMod p) ^ 4 * ((2 * (V : ZMod p)) ^ 4)⁻¹ := by rw [mul_pow, ← inv_pow]
      _ = (-(2 * (V : ZMod p)) ^ 4) * ((2 * (V : ZMod p)) ^ 4)⁻¹ := by
          rw [show (U : ZMod p) ^ 4 = -(2 * (V : ZMod p)) ^ 4 by linear_combination hfour]
      _ = -1 := by rw [neg_mul, mul_inv_cancel₀ h4ne]
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hp2)
    omega
  have hV0 : (V : ZMod p) = 0 := (mul_eq_zero.mp h2V0).resolve_left h2ne0
  have hU40 : (U : ZMod p) ^ 4 = 0 := by
    rw [h2V0, zero_pow (by norm_num : 4 ≠ 0), add_zero] at hfour; exact hfour
  have hU20 : (U : ZMod p) ^ 2 = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU40 : ((U : ZMod p) ^ 2) * ((U : ZMod p) ^ 2) = 0)
  have hU0 : (U : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hU20 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma alphaDualHom_2pq_mod_eight_eq_five_apply_zero
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (Q : (EnDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) :
    alphaDualHom (by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne' :
      ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0) Q = 0 := by
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have h2pqZ0 : (2 * (p : ℤ) * (q : ℤ)) ≠ 0 :=
    by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  have h2pqQ0 : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  let S : Finset ℕ := {2, p, q}
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> [exact Nat.prime_two; exact hp; exact hq]
  have hsupp : ∀ Q' : (EnDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
      ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q')) := by
    intro Q' r hr hrS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 2 * (p : ℤ) * (q : ℤ)) h2pqZ0 Q'
    have hr_sup : r ∉ supportPrimes (2 * (p : ℤ) * (q : ℤ)) := by
      intro hs; apply hrS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : r ∣ 2 * (2 * p * q) := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] using hs.2.1
      rcases hr.dvd_mul.mp hdvd with h2d | h2pd
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2d]; simp [S]
      · rcases hr.dvd_mul.mp h2pd with h2pd' | hqd'
        · rcases hr.dvd_mul.mp h2pd' with h2d' | hpd'
          · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2d']; simp [S]
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hpd']; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hqd']; simp [S]
    have hpar := hmem r hr hr_sup
    change padicParity r (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 2 * (p : ℤ) * (q : ℤ)) h2pqZ0 S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd : d ∣ 2 * p * q := by
    have h1 := oddSupportProd_dvd_prod S (alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)
    have hprod : ∏ x ∈ S, x = 2 * p * q := by
      rw [Finset.prod_insert (by simp [hp_ne2.symm, hq_ne2.symm]), Finset.prod_pair hpq, mul_assoc]
    rwa [hprod] at h1
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q :=
      alphaDual_pos ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) h2pqQ0 Q
    have hall : ∀ r' : ℕ, r'.Prime →
        Even (padicValRat r' (alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q)) := by
      intro r' hr'
      have ha_r : alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q = r ^ 2 := by
        have h1 : alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q = (d : ℚ) * r ^ 2 := ha_eq
        rw [h1, hd1]; simp
      rw [ha_r]; have : Fact r'.Prime := ⟨hr'⟩; rw [padicValRat.pow]; push_cast
      exact ⟨padicValRat r' r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk
      (Units.mk0 (alphaDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) Q) _)) = 0
    rw [sqClass_eq_one_of_pos_even' hpos (by simpa using hall)]; rfl
  · exfalso
    have hsqfree_2pq : Squarefree (2 * p * q) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro t ht ht2
      have ht_dvd : t ∣ 2 * p * q := dvd_trans (dvd_mul_right t t) ht2
      rcases ht.dvd_mul.mp ht_dvd with h2p | htq
      · rcases ht.dvd_mul.mp h2p with h2 | htp
        · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2; subst this
          have : 2 ∣ p * q := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
            (by simpa [pow_two, mul_assoc] using ht2)
          rcases Nat.prime_two.dvd_mul.mp this with h2p' | h2q'
          · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p').symm
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q').symm
        · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp; subst this
          have : t * t ∣ t * (2 * q) := by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2
          have : t ∣ 2 * q := (Nat.mul_dvd_mul_iff_left ht.pos).mp this
          rcases ht.dvd_mul.mp this with h2 | hq'
          · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
          · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hq).mp hq')
      · have := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq; subst this
        have : t * t ∣ t * (2 * p) := by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2
        have : t ∣ 2 * p := (Nat.mul_dvd_mul_iff_left ht.pos).mp this
        rcases ht.dvd_mul.mp this with h2 | hp'
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
        · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hp).mp hp').symm
    have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hd1)
    obtain ⟨t, ht_prime, ht_dvd_d⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
    have hnot_one : 1 = (d : ℚ) * r ^ 2 → False := by
      intro h1
      have hlt := congrArg (padicValRat t) h1
      have : Fact t.Prime := ⟨ht_prime⟩
      obtain ⟨m, hm_eq⟩ := id ht_dvd_d
      have ht_ndvd_m : ¬ (t : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have ht2 : t * t ∣ 2 * p * q :=
          dvd_trans (by rw [hm_eq]; exact mul_dvd_mul_left t (Int.ofNat_dvd.mp hmZ)) hd_dvd
        exact ht_prime.ne_one (Nat.isUnit_iff.mp (hsqfree_2pq t ht2))
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [show (d : ℚ) * r ^ 2 = (t : ℚ) * ((m : ℚ) * r ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast ht_prime.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' ht_prime,
          show padicValRat t (m : ℚ) = 0 from by
            simpa using padicValRat_int_zero_of_not_dvd' ht_prime ht_ndvd_m,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt; omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 2 * p * q ∣ 4 * (2 * p * q) ^ 2 by
          refine ⟨8 * p * q, by ring⟩)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * (2 * (p : ℤ) * (q : ℤ)) ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 2 * (p : ℤ) * (q : ℤ)) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        by_cases h2d : 2 ∣ d
        · have hd_mod4 : (d : ℤ) % 4 = 2 := by
            obtain ⟨d₀, hd₀⟩ := h2d
            have hd0_odd : d₀ % 2 = 1 := by
              have h2d0 : ¬ 2 ∣ d₀ := fun h =>
                Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsqfree_2pq 2 (dvd_trans (by rw [hd₀]; exact mul_dvd_mul_left 2 h) hd_dvd)))
              omega
            rw [hd₀]; omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨k, hk⟩ := hd_dvd
            have hc_eq : cN = 8 * k * (p * q) := by
              have hdcN : d * cN = 16 * (p * q) ^ 2 := by rw [← hcN]; ring
              have hk' : d * k = 2 * p * q := hk.symm
              apply mul_left_cancel₀ hd_pos.ne'
              calc d * cN = 16 * (p * q) ^ 2 := hdcN
                _ = 8 * (2 * p * q) * (p * q) := by ring
                _ = 8 * (d * k) * (p * q) := by rw [hk']
                _ = d * (8 * k * (p * q)) := by ring
            have hk_odd : k % 2 = 1 := by
              have h2k : ¬ 2 ∣ k := by
                intro h2k
                have : 4 ∣ 2 * p * q := by
                  obtain ⟨d₀, hd₀⟩ := h2d
                  obtain ⟨k₀, hk₀⟩ := h2k
                  refine ⟨d₀ * k₀, ?_⟩
                  calc 2 * p * q = d * k := hk
                    _ = (2 * d₀) * (2 * k₀) := by rw [hd₀, hk₀]
                    _ = 4 * (d₀ * k₀) := by ring
                have : 2 ∣ p * q := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
                  (by simpa [mul_assoc] using this)
                rcases Nat.prime_two.dvd_mul.mp this with h2p | h2q
                · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
                · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
              omega
            rw [hc_eq]
            have hpq_odd : (p * q) % 2 = 1 := by
              rw [Nat.mul_mod]
              have hp2 : p % 2 = 1 := by omega
              have hq2 : q % 2 = 1 := by omega
              rw [hp2, hq2]
            have hmod16 : (8 * k * (p * q) : ℕ) % 16 = 8 := by
              have hk1 : k = 2 * (k / 2) + 1 := by omega
              have hpq1 : p * q = 2 * ((p * q) / 2) + 1 := by omega
              rw [hk1, hpq1]
              have h8 : 8 * (2 * (k / 2) + 1) * (2 * ((p * q) / 2) + 1) =
                  16 * (2 * (k / 2) * ((p * q) / 2) + (k / 2) + ((p * q) / 2)) + 8 := by ring
              omega
            omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        · have hd_pq : d ∣ p * q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd_dvd)
          by_cases hpd : p ∣ d
          · by_cases hqd : q ∣ d
            · have hpq_d : p * q ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))) hpd hqd
              have hd_eq : d = p * q := Nat.dvd_antisymm hd_pq hpq_d
              have hc_eq : cN = 16 * p * q := by
                apply mul_left_cancel₀ (mul_pos hp.pos hq.pos).ne'
                have hdcN : d * cN = 16 * (p * q) ^ 2 := by rw [← hcN]; ring
                calc (p * q) * cN = d * cN := by rw [hd_eq]
                  _ = 16 * (p * q) ^ 2 := hdcN
                  _ = (p * q) * (16 * p * q) := by ring
              have heq' : W ^ 2 = (p : ℤ) * (q : ℤ) * U ^ 4 + 16 * (p : ℤ) * (q : ℤ) * V ^ 4 := by
                rw [hd_eq, hc_eq] at heq; simpa [Nat.cast_mul, mul_assoc] using heq
              exact no_primitive_sol_dual_pq_2pq_mod8_eq_5 hp hq hpq hp8 hcop heq'
            · have hd_eq : d = p := by
                have : d ∣ p := (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd_pq
                exact (hp.eq_one_or_self_of_dvd d this).resolve_left hd1
              have hc_eq : cN = 16 * p * q ^ 2 := by
                apply mul_left_cancel₀ hp.ne_zero
                have hdcN : d * cN = 16 * (p * q) ^ 2 := by rw [← hcN]; ring
                calc p * cN = d * cN := by rw [hd_eq]
                  _ = 16 * (p * q) ^ 2 := hdcN
                  _ = p * (16 * p * q ^ 2) := by ring
              have heq' : W ^ 2 = (p : ℤ) * U ^ 4 + 16 * (p : ℤ) * (q : ℤ) ^ 2 * V ^ 4 := by
                rw [hd_eq, hc_eq] at heq; simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq
              exact no_primitive_sol_dual_p_2pq_mod8_eq_5 hp8 hq8 hcop heq'
          · have hqd : q ∣ d := by
              have : d ∣ q := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd_pq
              exact (hq.eq_one_or_self_of_dvd d this).resolve_left hd1 ▸ dvd_refl q
            have hd_eq : d = q := by
              have : d ∣ q := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd_pq
              exact (hq.eq_one_or_self_of_dvd d this).resolve_left hd1
            have hc_eq : cN = 16 * q * p ^ 2 := by
              apply mul_left_cancel₀ hq.ne_zero
              have hdcN : d * cN = 16 * (p * q) ^ 2 := by rw [← hcN]; ring
              calc q * cN = d * cN := by rw [hd_eq]
                _ = 16 * (p * q) ^ 2 := hdcN
                _ = q * (16 * q * p ^ 2) := by ring
            have heq' : W ^ 2 = (q : ℤ) * U ^ 4 + 16 * (q : ℤ) * (p : ℤ) ^ 2 * V ^ 4 := by
              rw [hd_eq, hc_eq] at heq; simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq
            exact no_primitive_sol_dual_p_2pq_mod8_eq_5 hq8 hp8 hcop heq'

private lemma no_primitive_sol_primary_2_2pq_mod8_eq_5
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp8 : p % 8 = 5)
    (s : ℤ) (hs : s = 1 ∨ s = -1) {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * 2 * U ^ 4 - s * (2 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2) * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hp_ne2 : p ≠ 2 := by omega
  have h2W : (2 : ℤ) ∣ W ^ 2 :=
    ⟨s * U ^ 4 - s * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * V ^ 4, by linear_combination heq⟩
  obtain ⟨W₁, rfl⟩ := hp2Z.dvd_of_dvd_pow h2W
  have heq1 : 2 * W₁ ^ 2 = s * U ^ 4 - s * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * V ^ 4 := by linarith
  have : Fact p.Prime := ⟨hp⟩
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hnot_sq_2s : ¬ IsSquare ((2 : ZMod p) * (s : ZMod p)) := by
    rcases hs with rfl | rfl
    · simpa using hnot_sq2
    · simpa [mul_comm] using zmod_nonsquare_mul (by norm_num : (-1 : ZMod p) ≠ 0) hsq_neg1 hnot_sq2
  have hz1 := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz1; rw [ZMod.natCast_self] at hz1
  simp only [zero_pow two_ne_zero, zero_mul, mul_zero, sub_zero] at hz1
  have hz1' : ((U : ZMod p) ^ 2) ^ 2 = (2 * (s : ZMod p)) * (W₁ : ZMod p) ^ 2 := by
    rcases hs with rfl | rfl
    · linear_combination -hz1
    · linear_combination hz1
  have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq_2s ((U : ZMod p) ^ 2) (W₁ : ZMod p) hz1'
  have hU0 : (U : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hsol1.1 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpW1 : (p : ℤ) ∣ W₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd W₁ p).mp hsol1.2
  obtain ⟨U₁, rfl⟩ := id hpU
  obtain ⟨W₂, rfl⟩ := id hpW1
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq2 : 2 * W₂ ^ 2 = s * (p : ℤ) ^ 2 * U₁ ^ 4 - s * (q : ℤ) ^ 2 * V ^ 4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0); linear_combination heq1
  have hz2 := congrArg (Int.cast : ℤ → ZMod p) heq2
  push_cast at hz2; rw [ZMod.natCast_self] at hz2
  simp only [zero_pow two_ne_zero, zero_mul, mul_zero, zero_sub] at hz2
  have hnot_sq_neg2s : ¬ IsSquare ((-2 : ZMod p) * (s : ZMod p)) := by
    rcases hs with rfl | rfl
    · simpa [mul_comm] using zmod_nonsquare_mul (by norm_num : (-1 : ZMod p) ≠ 0) hsq_neg1 hnot_sq2
    · simpa using hnot_sq2
  have hz2' : ((q : ZMod p) * (V : ZMod p) ^ 2) ^ 2 = ((-2 : ZMod p) * (s : ZMod p)) * (W₂ : ZMod p) ^ 2 := by
    rcases hs with rfl | rfl
    · linear_combination hz2
    · linear_combination -hz2
  have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq_neg2s ((q : ZMod p) * (V : ZMod p) ^ 2) (W₂ : ZMod p) hz2'
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
  have hV20 : (V : ZMod p) ^ 2 = 0 := (mul_eq_zero.mp hsol2.1).resolve_left hq_ne0
  have hV0 : (V : ZMod p) = 0 :=
    mul_self_eq_zero.mp (by linear_combination hV20 : (V : ZMod p) * (V : ZMod p) = 0)
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma no_primitive_sol_primary_pq_2pq_mod8_eq_5
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp8 : p % 8 = 5)
    (s : ℤ) (hs : s = 1 ∨ s = -1) {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * ((p : ℤ) * (q : ℤ)) * U ^ 4 - s * (4 * (p : ℤ) * (q : ℤ)) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ne2 : p ≠ 2 := by omega
  have hpW2 : (p : ℤ) ∣ W ^ 2 :=
    ⟨s * (q : ℤ) * U ^ 4 - s * (4 * (q : ℤ)) * V ^ 4, by linear_combination heq⟩
  obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq1 : (p : ℤ) * W₁ ^ 2 = s * (q : ℤ) * (U ^ 4 - 4 * V ^ 4) := by
    apply mul_left_cancel₀ hp0; linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz; rw [ZMod.natCast_self, zero_mul] at hz
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
  have hs_ne0 : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hfac : ((U : ZMod p) ^ 2 - 2 * (V : ZMod p) ^ 2) *
      ((U : ZMod p) ^ 2 + 2 * (V : ZMod p) ^ 2) = 0 := by
    have hmul : (s : ZMod p) * (q : ZMod p) * ((U : ZMod p) ^ 4 - 4 * (V : ZMod p) ^ 4) = 0 := by
      linear_combination -hz
    have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hs_ne0 hq_ne0)
    linear_combination h0
  have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hnot_sq_neg2 : ¬ IsSquare (-2 : ZMod p) := by
    simpa [mul_comm] using zmod_nonsquare_mul (by norm_num : (-1 : ZMod p) ≠ 0) hsq_neg1 hnot_sq2
  have hV0 : (V : ZMod p) = 0 := by
    by_contra hV_ne
    rcases mul_eq_zero.mp hfac with h1 | h2
    · apply hnot_sq2; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
      have hV2 : (V : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      calc (2 : ZMod p) = (2 * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
        _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
            rw [show 2 * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h1]
        _ = ((U : ZMod p) * (V : ZMod p)⁻¹) * ((U : ZMod p) * (V : ZMod p)⁻¹) := by ring
    · apply hnot_sq_neg2; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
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

private lemma isSquare_zmod_iff_symm {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) (hp4 : p % 4 = 1) (hq2 : q ≠ 2) :
    IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_ne0 : (p : ZMod q) ≠ 0 := by
    intro h0
    have hqdp : (q : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd.mp hqdp)).symm
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
  have hqr := legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2
  have h1 : legendreSym q (p : ℤ) = 1 ↔ IsSquare (p : ZMod q) := by
    simpa using @legendreSym.eq_one_iff q _ (p : ℤ) (by simpa using hp_ne0)
  have h2 : legendreSym p (q : ℤ) = 1 ↔ IsSquare (q : ZMod p) := by
    simpa using @legendreSym.eq_one_iff p _ (q : ℤ) (by simpa using hq_ne0)
  rw [← h1, ← h2, hqr]

private lemma no_primitive_sol_primary_p_2pq_mod8_eq_5
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (s : ℤ) (hs : s = 1 ∨ s = -1) {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * (p : ℤ) * U ^ 4 - s * (4 * (p : ℤ) * (q : ℤ) ^ 2) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  by_cases hsq_pq : IsSquare (p : ZMod q)
  · have hsq_qp : IsSquare (q : ZMod p) :=
      (isSquare_zmod_iff_symm hp hq hpq (by omega) hq_ne2).mp hsq_pq
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpW2 : (p : ℤ) ∣ W ^ 2 :=
      ⟨s * U ^ 4 - s * (4 * (q : ℤ) ^ 2) * V ^ 4, by linear_combination heq⟩
    obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have heq1 : (p : ℤ) * W₁ ^ 2 = s * (U ^ 4 - 4 * (q : ℤ) ^ 2 * V ^ 4) := by
      apply mul_left_cancel₀ hp0; linear_combination heq
    have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
    push_cast at hz; rw [ZMod.natCast_self, zero_mul] at hz
    have hs_ne0 : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
    have hfac : ((U : ZMod p) ^ 2 - 2 * (q : ZMod p) * (V : ZMod p) ^ 2) *
        ((U : ZMod p) ^ 2 + 2 * (q : ZMod p) * (V : ZMod p) ^ 2) = 0 := by
      have hmul : (s : ZMod p) * ((U : ZMod p) ^ 4 - 4 * (q : ZMod p) ^ 2 * (V : ZMod p) ^ 4) = 0 := by
        linear_combination -hz
      have h0 := (mul_eq_zero.mp hmul).resolve_left hs_ne0
      linear_combination h0
    have hnot_sq2 : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff hp_ne2]; omega
    have hsq_neg1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hnot_sq_2q : ¬ IsSquare (2 * (q : ZMod p)) := by
      have hq_ne0 : (q : ZMod p) ≠ 0 := by
        intro h0
        have hpdq : (p : ℤ) ∣ (q : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp (by simpa using h0)
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd.mp hpdq))
      rw [mul_comm]; exact zmod_nonsquare_mul hq_ne0 hsq_qp hnot_sq2
    have hnot_sq_neg2q : ¬ IsSquare (-2 * (q : ZMod p)) := by
      rw [show (-2 * (q : ZMod p)) = (-1) * (2 * (q : ZMod p)) by ring]
      exact zmod_nonsquare_mul (by norm_num : (-1 : ZMod p) ≠ 0) hsq_neg1 hnot_sq_2q
    have hV0 : (V : ZMod p) = 0 := by
      by_contra hV_ne
      have hV2 : (V : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      rcases mul_eq_zero.mp hfac with h1 | h2
      · apply hnot_sq_2q; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
        calc (2 * (q : ZMod p)) = (2 * (q : ZMod p) * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
          _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [show 2 * (q : ZMod p) * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h1]
          _ = ((U : ZMod p) * (V : ZMod p)⁻¹) * ((U : ZMod p) * (V : ZMod p)⁻¹) := by ring
      · apply hnot_sq_neg2q; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
        calc (-2 * (q : ZMod p)) = (-2 * (q : ZMod p) * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
          _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [show -2 * (q : ZMod p) * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h2]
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
  · have hsq_neg1 : IsSquare (-1 : ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hnot_sq_sp : ¬ IsSquare ((s : ZMod q) * (p : ZMod q)) := by
      rcases hs with rfl | rfl
      · simpa using hsq_pq
      · simpa using zmod_nonsquare_mul (by norm_num : (-1 : ZMod q) ≠ 0) hsq_neg1 hsq_pq
    have hz1 := congrArg (Int.cast : ℤ → ZMod q) heq
    push_cast at hz1; rw [ZMod.natCast_self] at hz1
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at hz1
    have hz1' : (W : ZMod q) ^ 2 = ((s : ZMod q) * (p : ZMod q)) * ((U : ZMod q) ^ 2) ^ 2 := by
      linear_combination hz1
    have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq_sp (W : ZMod q) ((U : ZMod q) ^ 2) hz1'
    have hU0 : (U : ZMod q) = 0 :=
      mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod q) * (U : ZMod q) = 0)
    have hqU : (q : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U q).mp hU0
    have hqW : (q : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W q).mp hsol1.1
    obtain ⟨U₁, rfl⟩ := id hqU
    obtain ⟨W₁, rfl⟩ := id hqW
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have heq2 : W₁ ^ 2 = s * (p : ℤ) * (q : ℤ) ^ 2 * U₁ ^ 4 - s * (4 * (p : ℤ)) * V ^ 4 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hq0); linear_combination heq
    have hz2 := congrArg (Int.cast : ℤ → ZMod q) heq2
    push_cast at hz2; rw [ZMod.natCast_self] at hz2
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_sub] at hz2
    have hnot_sq_neg_sp : ¬ IsSquare ((-1 : ZMod q) * ((s : ZMod q) * (p : ZMod q))) :=
      zmod_nonsquare_mul (by norm_num : (-1 : ZMod q) ≠ 0) hsq_neg1 hnot_sq_sp
    have hz2' : (W₁ : ZMod q) ^ 2 =
        ((-1 : ZMod q) * ((s : ZMod q) * (p : ZMod q))) * (2 * (V : ZMod q) ^ 2) ^ 2 := by
      linear_combination hz2
    have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq_neg_sp (W₁ : ZMod q) (2 * (V : ZMod q) ^ 2) hz2'
    have h2_ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hq2 : (q : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 q).mp (by simpa using h0)
      have : q ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hq2)
      omega
    have hV2 : (V : ZMod q) ^ 2 = 0 := (mul_eq_zero.mp hsol2.2).resolve_left h2_ne0
    have hV0 : (V : ZMod q) = 0 :=
      mul_self_eq_zero.mp (by linear_combination hV2 : (V : ZMod q) * (V : ZMod q) = 0)
    have hqV : (q : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V q).mp hV0
    have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' hqU hqV
    have hq2 : 2 ≤ q := hq.two_le
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma no_primitive_sol_primary_2p_2pq_mod8_eq_5
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (s : ℤ) (hs : s = 1 ∨ s = -1) {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = s * (2 * (p : ℤ)) * U ^ 4 - s * (2 * (p : ℤ) * (q : ℤ) ^ 2) * V ^ 4) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  by_cases hsq_pq : IsSquare (p : ZMod q)
  · have hnot_sq2 : ¬ IsSquare (2 : ZMod q) := by rw [ZMod.exists_sq_eq_two_iff hq_ne2]; omega
    have hsq_neg1 : IsSquare (-1 : ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hsq_sp : IsSquare ((s : ZMod q) * (p : ZMod q)) := by
      rcases hs with rfl | rfl
      · simpa using hsq_pq
      · obtain ⟨u, hu⟩ := hsq_neg1; obtain ⟨v, hv⟩ := hsq_pq
        simp only [Int.cast_neg, Int.cast_one]
        exact ⟨u * v, by calc (-1 : ZMod q) * (p : ZMod q) = (u * u) * (v * v) := by rw [← hu, ← hv]
          _ = (u * v) * (u * v) := by ring⟩
    have hnot_sq_2sp : ¬ IsSquare ((2 : ZMod q) * ((s : ZMod q) * (p : ZMod q))) := by
      have hsp_ne0 : ((s : ZMod q) * (p : ZMod q)) ≠ 0 := by
        have hs_ne0 : (s : ZMod q) ≠ 0 := by rcases hs with rfl | rfl <;> simp
        have hp_ne0 : (p : ZMod q) ≠ 0 := by
          intro h0
          have hqdp : (q : ℤ) ∣ (p : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp (by simpa using h0)
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd.mp hqdp)).symm
        exact mul_ne_zero hs_ne0 hp_ne0
      rw [mul_comm]; exact zmod_nonsquare_mul hsp_ne0 hsq_sp hnot_sq2
    have hz1 := congrArg (Int.cast : ℤ → ZMod q) heq
    push_cast at hz1; rw [ZMod.natCast_self] at hz1
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at hz1
    have hz1' : (W : ZMod q) ^ 2 = ((2 : ZMod q) * ((s : ZMod q) * (p : ZMod q))) * ((U : ZMod q) ^ 2) ^ 2 := by
      linear_combination hz1
    have hsol1 := zmod_sq_eq_zero_of_non_square hnot_sq_2sp (W : ZMod q) ((U : ZMod q) ^ 2) hz1'
    have hU0 : (U : ZMod q) = 0 :=
      mul_self_eq_zero.mp (by linear_combination hsol1.2 : (U : ZMod q) * (U : ZMod q) = 0)
    have hqU : (q : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U q).mp hU0
    have hqW : (q : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W q).mp hsol1.1
    obtain ⟨U₁, rfl⟩ := id hqU
    obtain ⟨W₁, rfl⟩ := id hqW
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have heq2 : W₁ ^ 2 = s * (2 * (p : ℤ)) * (q : ℤ) ^ 2 * U₁ ^ 4 - s * (2 * (p : ℤ)) * V ^ 4 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hq0); linear_combination heq
    have hz2 := congrArg (Int.cast : ℤ → ZMod q) heq2
    push_cast at hz2; rw [ZMod.natCast_self] at hz2
    simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_sub] at hz2
    have hnot_sq_neg2sp : ¬ IsSquare ((-1 : ZMod q) * ((2 : ZMod q) * ((s : ZMod q) * (p : ZMod q)))) :=
      zmod_nonsquare_mul (by norm_num : (-1 : ZMod q) ≠ 0) hsq_neg1 hnot_sq_2sp
    have hz2' : (W₁ : ZMod q) ^ 2 =
        ((-1 : ZMod q) * ((2 : ZMod q) * ((s : ZMod q) * (p : ZMod q)))) * ((V : ZMod q) ^ 2) ^ 2 := by
      linear_combination hz2
    have hsol2 := zmod_sq_eq_zero_of_non_square hnot_sq_neg2sp (W₁ : ZMod q) ((V : ZMod q) ^ 2) hz2'
    have hV2 : (V : ZMod q) ^ 2 = 0 := hsol2.2
    have hV0 : (V : ZMod q) = 0 :=
      mul_self_eq_zero.mp (by linear_combination hV2 : (V : ZMod q) * (V : ZMod q) = 0)
    have hqV : (q : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V q).mp hV0
    have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' hqU hqV
    have hq2 : 2 ≤ q := hq.two_le
    rcases Int.isUnit_iff.mp hunit with h | h <;> omega
  · have hnot_sq_qp : ¬ IsSquare (q : ZMod p) := by
      rw [← isSquare_zmod_iff_symm hp hq hpq (by omega) hq_ne2]; exact hsq_pq
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpW2 : (p : ℤ) ∣ W ^ 2 :=
      ⟨s * 2 * U ^ 4 - s * (2 * (q : ℤ) ^ 2) * V ^ 4, by linear_combination heq⟩
    obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have heq1 : (p : ℤ) * W₁ ^ 2 = s * 2 * (U ^ 4 - (q : ℤ) ^ 2 * V ^ 4) := by
      apply mul_left_cancel₀ hp0; linear_combination heq
    have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
    push_cast at hz; rw [ZMod.natCast_self, zero_mul] at hz
    have hs_ne0 : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hp2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hp2)
      omega
    have hfac : ((U : ZMod p) ^ 2 - (q : ZMod p) * (V : ZMod p) ^ 2) *
        ((U : ZMod p) ^ 2 + (q : ZMod p) * (V : ZMod p) ^ 2) = 0 := by
      have hmul : (s : ZMod p) * 2 * ((U : ZMod p) ^ 4 - (q : ZMod p) ^ 2 * (V : ZMod p) ^ 4) = 0 := by
        linear_combination -hz
      have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hs_ne0 h2_ne0)
      linear_combination h0
    have hsq_neg1 : IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hnot_sq_negq : ¬ IsSquare (-(q : ZMod p)) := by
      rw [show -(q : ZMod p) = (-1) * (q : ZMod p) by ring]
      exact zmod_nonsquare_mul (by norm_num : (-1 : ZMod p) ≠ 0) hsq_neg1 hnot_sq_qp
    have hV0 : (V : ZMod p) = 0 := by
      by_contra hV_ne
      have hV2 : (V : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      rcases mul_eq_zero.mp hfac with h1 | h2
      · apply hnot_sq_qp; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
        calc (q : ZMod p) = ((q : ZMod p) * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
          _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [show (q : ZMod p) * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h1]
          _ = ((U : ZMod p) * (V : ZMod p)⁻¹) * ((U : ZMod p) * (V : ZMod p)⁻¹) := by ring
      · apply hnot_sq_negq; refine ⟨(U : ZMod p) * (V : ZMod p)⁻¹, ?_⟩
        calc (-(q : ZMod p)) = (-(q : ZMod p) * (V : ZMod p) ^ 2) * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hV2, mul_one]
          _ = (U : ZMod p) ^ 2 * ((V : ZMod p) ^ 2)⁻¹ := by
              rw [show -(q : ZMod p) * (V : ZMod p) ^ 2 = (U : ZMod p) ^ 2 by linear_combination -h2]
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

private lemma card_range_alphaHom_2pq_mod_eight_eq_five_le_four
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) :
    Nat.card (Set.range (alphaHom
      (by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne' :
        ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 4 := by
  have hp_ne2 : p ≠ 2 := by omega
  have hq_ne2 : q ≠ 2 := by omega
  let hnZ : 2 * (p : ℤ) * (q : ℤ) ≠ 0 :=
    by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  let hnQ : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  let S : Finset ℕ := {2, p, q}
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> [exact Nat.prime_two; exact hp; exact hq]
  have hprod : ∏ r ∈ S, r = 2 * p * q := by
    rw [Finset.prod_insert (by simp [hp_ne2.symm, hq_ne2.symm]), Finset.prod_pair hpq, mul_assoc]
  have hsf_2pq : Squarefree (2 * p * q) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro t ht ht2
    have htd : t ∣ 2 * p * q := dvd_trans (dvd_mul_right t t) ht2
    rcases ht.dvd_mul.mp htd with h2p | htq
    · rcases ht.dvd_mul.mp h2p with h2 | htp
      · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2; subst this
        have : 2 ∣ p * q := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp
          (by simpa [pow_two, mul_assoc] using ht2)
        rcases Nat.prime_two.dvd_mul.mp this with h2p' | h2q'
        · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p').symm
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q').symm
      · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp htp; subst this
        have : t ∣ 2 * q := (Nat.mul_dvd_mul_iff_left ht.pos).mp (by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2)
        rcases ht.dvd_mul.mp this with h2 | hq'
        · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
        · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hq).mp hq')
    · have := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq; subst this
      have : t ∣ 2 * p := (Nat.mul_dvd_mul_iff_left ht.pos).mp (by simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using ht2)
      rcases ht.dvd_mul.mp this with h2 | hp'
      · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq ht hp).mp hp').symm
  have hpar_all_eq : ∀ P : (En ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
      padicParity 2 (alphaHom hnQ P).toMul = padicParity p (alphaHom hnQ P).toMul ∧
      padicParity p (alphaHom hnQ P).toMul = padicParity q (alphaHom hnQ P).toMul := by
    intro P
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          map_zero]
      rw [show (Additive.toMul (0 : Additive SqClass)) = 1 from rfl]
      simp only [map_one, and_self]
    · by_cases hx : x = 0
      · subst hx
        have hax : Units.mk0 (alpha ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) (.some 0 y hns))
            (alpha_ne_zero _ _) = Units.mk0 (-1 : ℚ) (by norm_num) := by
          ext; exact alpha_some_zero _ y hns
        change padicParity 2 (QuotientGroup.mk _) = padicParity p (QuotientGroup.mk _) ∧
               padicParity p (QuotientGroup.mk _) = padicParity q (QuotientGroup.mk _)
        rw [hax, (padicParity_eq_iff_even_iff Nat.prime_two hp (by norm_num)).mpr (by
              simp [padicValRat.neg, padicValRat.one]),
            (padicParity_eq_iff_even_iff hp hq (by norm_num)).mpr (by
              simp [padicValRat.neg, padicValRat.one])]
        exact ⟨rfl, rfl⟩
      · by_contra hne
        have hsupp : ∀ r : ℕ, r.Prime → r ∉ S → Even (padicValRat r x) := by
          intro r hr hrS
          have hr_ndvd : ¬ (r : ℤ) ∣ 2 * (p : ℤ) * (q : ℤ) := by
            intro hd; apply hrS
            have hdN : r ∣ 2 * p * q := Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, mul_assoc] using hd)
            rcases hr.dvd_mul.mp hdN with h2p | htq
            · rcases hr.dvd_mul.mp h2p with h2 | htp
              · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2]; simp [S]
              · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp htp]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp htq]; simp [S]
          exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
            ((En_equation_iff ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) x y).mp hns.1)
        obtain ⟨s, d, c, hs, hd_pos, hd_dvd, hdc, hd_iff, W, U, V, hcop, heq⟩ :=
          primary_signed_sqClass_int_equation hS (by rw [hprod]; exact hsf_2pq)
            (by rw [hprod]; exact ⟨2 * (p : ℤ) * (q : ℤ), by push_cast; ring⟩)
            hx ((En_equation_iff _ x y).mp hns.1) hsupp
        rw [hprod] at hd_dvd
        have hax : Units.mk0 (alpha ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) (.some x y hns))
            (alpha_ne_zero _ _) = Units.mk0 x hx := by ext; exact alpha_some_ne_zero hx hns
        have hnot_all : ¬ ((2 ∣ d ↔ p ∣ d) ∧ (p ∣ d ↔ q ∣ d)) := by
          rintro ⟨h2p, hpq'⟩
          apply hne
          change padicParity 2 (QuotientGroup.mk _) = padicParity p (QuotientGroup.mk _) ∧
                 padicParity p (QuotientGroup.mk _) = padicParity q (QuotientGroup.mk _)
          rw [hax, padicParity_eq_iff_even_iff Nat.prime_two hp hx,
              padicParity_eq_iff_even_iff hp hq hx]
          rw [hd_iff 2 Nat.prime_two, hd_iff p hp] at h2p
          rw [hd_iff p hp, hd_iff q hq] at hpq'
          exact ⟨by tauto, by tauto⟩
        -- Case split on divisibility of d by 2, p, q
        by_cases h2d : 2 ∣ d <;> by_cases hpd : p ∣ d <;> by_cases hqd : q ∣ d
        · exact hnot_all ⟨iff_of_true h2d hpd, iff_of_true hpd hqd⟩
        · -- d = 2 * p
          have hd_2p : d ∣ 2 * p :=
            (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd_dvd
          have h2p_d : 2 * p ∣ d :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)) h2d hpd
          have hd_eq : d = 2 * p := Nat.dvd_antisymm hd_2p h2p_d
          have hc_eq : c = 2 * p * q ^ 2 := by
            apply mul_left_cancel₀ (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc (2 * p) * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = (2 * p) * (2 * p * q ^ 2) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_2p_2pq_mod8_eq_5 hp hq hpq hp8 hq8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · -- d = 2 * q
          have hd_2q : d ∣ 2 * q := by
            have hd' : d ∣ (2 * q) * p := by simpa [mul_comm, mul_assoc, mul_left_comm] using hd_dvd
            exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd'
          have h2q_d : 2 * q ∣ d :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)) h2d hqd
          have hd_eq : d = 2 * q := Nat.dvd_antisymm hd_2q h2q_d
          have hc_eq : c = 2 * q * p ^ 2 := by
            apply mul_left_cancel₀ (mul_pos (by norm_num : 0 < 2) hq.pos).ne'
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc (2 * q) * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = (2 * q) * (2 * q * p ^ 2) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_2p_2pq_mod8_eq_5 hq hp hpq.symm hq8 hp8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · -- d = 2
          have hd_2 : d ∣ 2 := by
            have h1 : d ∣ 2 * p := (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd_dvd
            exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right h1
          have hd_eq : d = 2 := Nat.dvd_antisymm hd_2 h2d
          have hc_eq : c = 2 * p ^ 2 * q ^ 2 := by
            apply mul_left_cancel₀ (by norm_num : 2 ≠ 0)
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc 2 * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = 2 * (2 * p ^ 2 * q ^ 2) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_2_2pq_mod8_eq_5 hp hq hpq hp8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · -- d = p * q
          have hd_pq : d ∣ p * q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd_dvd)
          have hpq_d : p * q ∣ d :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))) hpd hqd
          have hd_eq : d = p * q := Nat.dvd_antisymm hd_pq hpq_d
          have hc_eq : c = 4 * p * q := by
            apply mul_left_cancel₀ (mul_pos hp.pos hq.pos).ne'
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc (p * q) * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = (p * q) * (4 * p * q) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_pq_2pq_mod8_eq_5 hp hq hpq hp8 s hs hcop
            (by simpa [Nat.cast_mul, mul_assoc] using heq)
        · -- d = p
          have hd_pq : d ∣ p * q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd_dvd)
          have hd_p : d ∣ p := (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd_pq
          have hd_eq : d = p := Nat.dvd_antisymm hd_p hpd
          have hc_eq : c = 4 * p * q ^ 2 := by
            apply mul_left_cancel₀ hp.ne_zero
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc p * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = p * (4 * p * q ^ 2) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_p_2pq_mod8_eq_5 hp hq hpq hp8 hq8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · -- d = q
          have hd_pq : d ∣ p * q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hd_dvd)
          have hd_q : d ∣ q := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd_pq
          have hd_eq : d = q := Nat.dvd_antisymm hd_q hqd
          have hc_eq : c = 4 * q * p ^ 2 := by
            apply mul_left_cancel₀ hq.ne_zero
            have hdcN : d * c = (2 * p * q) ^ 2 := by exact_mod_cast hdc
            calc q * c = d * c := by rw [hd_eq]
              _ = (2 * p * q) ^ 2 := hdcN
              _ = q * (4 * q * p ^ 2) := by ring
          rw [hd_eq, hc_eq] at heq
          exact no_primitive_sol_primary_p_2pq_mod8_eq_5 hq hp hpq.symm hq8 hp8 s hs hcop
            (by simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using heq)
        · exact hnot_all ⟨iff_of_false h2d hpd, iff_of_false hpd hqd⟩
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaHom hnQ) → Bool × Multiplicative (ZMod 2) :=
    fun y => (decide (0 < (u y : ℚ)), padicParity 2 (QuotientGroup.mk (u y)))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < (u y₁ : ℚ)) = decide (0 < (u y₂ : ℚ)) := congrArg Prod.fst h
    have hpar2 : padicParity 2 (QuotientGroup.mk (u y₁)) =
        padicParity 2 (QuotientGroup.mk (u y₂)) := congrArg Prod.snd h
    have hpar_y : ∀ y : Set.range (alphaHom hnQ),
        padicParity p (QuotientGroup.mk (u y)) = padicParity 2 (QuotientGroup.mk (u y)) ∧
        padicParity q (QuotientGroup.mk (u y)) = padicParity p (QuotientGroup.mk (u y)) := by
      rintro ⟨z, P, rfl⟩
      have h1 := hpar_all_eq P
      rw [hu ⟨_, P, rfl⟩]
      exact ⟨h1.1.symm, h1.2.symm⟩
    have hparp : padicParity p (QuotientGroup.mk (u y₁)) =
        padicParity p (QuotientGroup.mk (u y₂)) := by
      rw [(hpar_y y₁).1, (hpar_y y₂).1, hpar2]
    have hparq : padicParity q (QuotientGroup.mk (u y₁)) =
        padicParity q (QuotientGroup.mk (u y₂)) := by
      rw [(hpar_y y₁).2, (hpar_y y₂).2, hparp]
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
    have hv_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (v : ℚ)) := by
      intro r hr
      rw [← padicParity_mk_eq_one_iff hr]
      have hmul : padicParity r (QuotientGroup.mk v) =
          (padicParity r (QuotientGroup.mk (u y₁)))⁻¹ * padicParity r (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
      rw [hmul]
      by_cases hr2 : r = 2
      · subst hr2; rw [hpar2, inv_mul_cancel]
      · by_cases hrp : r = p
        · subst hrp; rw [hparp, inv_mul_cancel]
        · by_cases hrq : r = q
          · subst hrq; rw [hparq, inv_mul_cancel]
          · obtain ⟨P₁, hP₁⟩ := y₁.2
            obtain ⟨P₂, hP₂⟩ := y₂.2
            have hr_ndvd : ¬ (r : ℤ) ∣ 2 * (p : ℤ) * (q : ℤ) := by
              intro hd
              have hdN : r ∣ 2 * p * q := Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, mul_assoc] using hd)
              rcases hr.dvd_mul.mp hdN with h2p | htq
              · rcases hr.dvd_mul.mp h2p with h2 | htp
                · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
                · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp htp)
              · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp htq)
            have hpar_P : ∀ P : (En ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point,
                padicParity r (alphaHom hnQ P).toMul = 1 := by
              intro P
              change padicParity r (QuotientGroup.mk _) = 1
              rw [padicParity_mk_eq_one_iff hr, Units.val_mk0]
              rcases P with _ | ⟨x, y, hns⟩
              · rw [show (Affine.Point.zero : (En ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
                    alpha_zero]; simp
              · by_cases hx : x = 0
                · subst hx; rw [alpha_some_zero]; simp
                · rw [alpha_some_ne_zero hx]
                  exact even_padicValRat_of_En_not_dvd hnZ hr hr_ndvd hx
                    ((En_equation_iff _ x y).mp hns.1)
            rw [hu y₁, ← hP₁, hpar_P P₁, hu y₂, ← hP₂, hpar_P P₂, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq_u : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    apply Subtype.ext; apply Additive.toMul.injective
    rw [← hu y₁, ← hu y₂, heq_u]
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcardB : Nat.card (Bool × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, hcardM]
  exact hle.trans_eq hcardB

/-- **Infinite 2-Prime Rank-0 Family B**: for distinct primes `p ≡ q ≡ 5 (mod 8)`,
`mwRank (2 * p * q) = 0`. -/
theorem mwRank_two_mul_primes_mod_eight_eq_five
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) : mwRank (2 * p * q) = 0 := by
  have h2pq0 : 2 * (p : ℤ) * (q : ℤ) ≠ 0 :=
    by exact_mod_cast (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  have h1 := card_range_alphaHom_2pq_mod_eight_eq_five_le_four hp hq hpq hp8 hq8
  have h2 : Nat.card (Set.range (alphaDualHom
      (by exact_mod_cast h2pq0 : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom
        (by exact_mod_cast h2pq0 : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext
        ((alphaDualHom_2pq_mod_eight_eq_five_apply_zero hp hq hpq hp8 hq8 Q₁).trans
         (alphaDualHom_2pq_mod_eight_eq_five_apply_zero hp hq hpq hp8 hq8 Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank (2 * p * q) ≤ 4 := by
    calc 4 * 2 ^ mwRank (2 * p * q)
        ≤ Nat.card (Set.range (alphaHom (by exact_mod_cast h2pq0 : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by exact_mod_cast h2pq0 : ((2 * (p : ℤ) * (q : ℤ) : ℤ) : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le (2 * (p : ℤ) * (q : ℤ)) h2pq0
      _ ≤ 4 * 1 := Nat.mul_le_mul h1 h2
      _ = 4 := by norm_num
  have hpow : 2 ^ mwRank (2 * p * q) ≤ 1 := by omega
  by_contra hne
  have h2le : 2 ≤ 2 ^ mwRank (2 * p * q) := Nat.le_self_pow hne 2
  omega

/-- No `2 * p * q` for distinct primes `p ≡ q ≡ 5 (mod 8)` is a congruent number. -/
theorem not_isCongruentNumber_two_mul_primes_mod_eight_eq_five
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) : ¬ IsCongruentNumber (2 * p * q) := by
  apply all_two_torsion_of_mwRank_eq_zero
    (mul_pos (mul_pos (by norm_num : 0 < 2) hp.pos) hq.pos).ne'
  simpa [Nat.cast_mul, mul_assoc] using mwRank_two_mul_primes_mod_eight_eq_five hp hq hpq hp8 hq8

theorem twoIsogenyShaBound_two_mul_primes_mod_eight_eq_five
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) : twoIsogenyShaBound (2 * p * q) 4 1 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt
    (by rw [mwRank_two_mul_primes_mod_eight_eq_five hp hq hpq hp8 hq8]; norm_num)
    (by rw [mwRank_two_mul_primes_mod_eight_eq_five hp hq hpq hp8 hq8]; norm_num)

end InfiniteFamily2PQ5Mod8

section RankOneShaBounds

theorem twoIsogenyShaBound_13_eq_one : twoIsogenyShaBound 13 4 3 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt (by rw [mwRank_13_eq_one]; norm_num)
    (by rw [mwRank_13_eq_one]; norm_num)

theorem twoIsogenyShaBound_23_eq_one : twoIsogenyShaBound 23 4 2 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt (by rw [mwRank_23_eq_one]; norm_num)
    (by rw [mwRank_23_eq_one]; norm_num)

theorem twoIsogenyShaBound_29_eq_one : twoIsogenyShaBound 29 4 3 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt (by rw [mwRank_29_eq_one]; norm_num)
    (by rw [mwRank_29_eq_one]; norm_num)

theorem twoIsogenyShaBound_31_eq_one : twoIsogenyShaBound 31 4 2 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt (by rw [mwRank_31_eq_one]; norm_num)
    (by rw [mwRank_31_eq_one]; norm_num)

end RankOneShaBounds

end Bsd389a1

