import Mathlib.Tactic
import Bsd389a1.MordellWeilRank
import Bsd389a1.TwoDescentImage
import Bsd389a1.CongruentNumberEquivalence

/-!
# Exact Rank `0` & Non-Congruent Proofs for `E_2` and `E_3` via Local 2-Descent

Building directly on `Bsd389a1.MordellWeilRank`, `Bsd389a1.TwoDescentImage`, and
`Bsd389a1.CongruentNumberEquivalence`, we formalize:

1. Exact 2-descent rank `0` for `E_2 : y^2 = x^3 - 4 x` (`mwRank_2_eq_zero`):
   `im(α_2) ⊆ Q_S_2 {2}` gives `|im(α_2)| ≤ 4`, and the 2-adic descent obstruction
   `W^2 = 2 U^4 + 8 V^4` forces `im(α'_2) = {0}`.
2. Exact 2-descent rank `0` for `E_3 : y^2 = x^3 - 9 x` (`mwRank_3_eq_zero`):
   `im(α_3) ⊆ Q_S_2 {3}` gives `|im(α_3)| ≤ 4`, and mod-3 descent obstructions for
   `d ∈ {2, 3, 6}` force `im(α'_3) = {0}`.
3. Elimination of odd-order torsion via formal-group `p`-adic integrality (`E₁(p)`)
   together with reduction mod `3` on `E_2` and mod `5` on `E_3`, yielding:
   - `En2_card_eq_four` and `not_isCongruentNumber_two`,
   - `En3_card_eq_four` and `not_isCongruentNumber_three`.
-/

namespace Bsd389a1

open WeierstrassCurve

section LocalTwoDescentHelpers

private noncomputable def sqClassSign' (c : SqClass) : Bool :=
  Quotient.liftOn' c (fun u : ℚˣ => decide (0 < (u : ℚ))) (by
    intro u v huv
    change (QuotientGroup.leftRel sqSubgroup) u v at huv
    rw [QuotientGroup.leftRel_apply] at huv
    obtain ⟨s, hs⟩ := huv
    have huv' : (v : ℚ) = (u : ℚ) * (s : ℚ) ^ 2 := by
      have := congrArg (fun x : ℚˣ => (u : ℚ) * (x : ℚ)) hs
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] at this
      have hmul : (v : ℚ) = (u : ℚ) * ((u : ℚ)⁻¹ * (v : ℚ)) := by field_simp [u.ne_zero]
      rw [hmul, this]
      simp [sq]
    have hs2 : 0 < (s : ℚ) ^ 2 := sq_pos_of_ne_zero s.ne_zero
    simp only [decide_eq_decide]
    rw [huv', mul_pos_iff_of_pos_right hs2])

private lemma sqClass_eq_one_of_pos_even {u : ℚˣ} (hu : 0 < (u : ℚ))
    (heven : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ))) :
    (QuotientGroup.mk u : SqClass) = 1 := by
  rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff]
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu.le, heven⟩
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact u.ne_zero hr
  exact ⟨r, hr0, by simpa [sq] using hr⟩

private lemma card_Q_S_2_singleton_le (p : ℕ) :
    Nat.card (Q_S_2 ({p} : Finset ℕ)) ≤ 4 := by
  have : Finite (Q_S_2 ({p} : Finset ℕ)) := finite_Q_S_2 {p}
  let sig : Q_S_2 ({p} : Finset ℕ) → Bool × Multiplicative (ZMod 2) :=
    fun c => (sqClassSign' c.1, padicParity p c.1)
  have hsig_inj : Function.Injective sig := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hsig
    ext1
    obtain ⟨hsign, hpar⟩ := Prod.ext_iff.mp hsig
    induction c₁ using QuotientGroup.induction_on with
    | H u =>
      induction c₂ using QuotientGroup.induction_on with
      | H v =>
        rw [QuotientGroup.eq, sqSubgroup_mem_iff]
        have hsgn : decide (0 < (u : ℚ)) = decide (0 < (v : ℚ)) := hsign
        have hw_pos : 0 ≤ ((u⁻¹ * v : ℚˣ) : ℚ) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          rcases lt_trichotomy (0 : ℚ) (u : ℚ) with hu | hu | hu
          · have hv : 0 < (v : ℚ) := by
              have : decide (0 < (v : ℚ)) = true := by rw [← hsgn]; simp [hu]
              exact decide_eq_true_iff.mp this
            exact (mul_pos (inv_pos.mpr hu) hv).le
          · exact absurd hu.symm u.ne_zero
          · have hv : (v : ℚ) < 0 := by
              have : decide (0 < (v : ℚ)) = false := by rw [← hsgn]; simp [hu.not_gt]
              exact lt_of_le_of_ne (not_lt.mp (decide_eq_false_iff_not.mp this)) v.ne_zero
            exact (mul_pos_of_neg_of_neg (inv_lt_zero.mpr hu) hv).le
        have hw_even : ∀ q : ℕ, q.Prime → Even (padicValRat q ((u⁻¹ * v : ℚˣ) : ℚ)) := by
          intro q hq
          rw [← padicParity_mk_eq_one_iff hq, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              map_mul, map_inv, inv_mul_eq_one]
          by_cases hqp : q = p
          · subst hqp; exact hpar
          · have hq_not_mem : q ∉ ({p} : Finset ℕ) := by simpa using hqp
            rw [hc₁ q hq hq_not_mem, hc₂ q hq hq_not_mem]
        obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hw_pos, hw_even⟩
        have hr0 : r ≠ 0 := by
          intro hr0
          rw [hr0, mul_zero] at hr
          exact (u⁻¹ * v).ne_zero hr
        exact ⟨r, hr0, by simpa [sq] using hr⟩
  have hle := Nat.card_le_card_of_injective sig hsig_inj
  have hcard : Nat.card (Bool × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
    have hm : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
    rw [hm]
  exact hle.trans_eq hcard

private lemma card_range_alphaHom_prime_le_four {p : ℕ} (hp : p.Prime) :
    Nat.card (Set.range (alphaHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) ≤ 4 := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : Finite (Q_S_2 ({p} : Finset ℕ)) := finite_Q_S_2 {p}
  have hmem : ∀ P : (En (p : ℚ)).toAffine.Point,
      (alphaHom hpQ P).toMul ∈ Q_S_2 ({p} : Finset ℕ) := by
    intro P q hq hqp
    change padicParity q (QuotientGroup.mk _) = 1
    rw [padicParity_mk_eq_one_iff hq]
    have hq_ne : q ≠ p := by simpa using hqp
    have hq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := by
      intro hdvd
      have hdvdN : q ∣ p := Int.natCast_dvd.mp hdvd
      exact hq_ne ((hp.eq_one_or_self_of_dvd q hdvdN).resolve_left hq.ne_one)
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En (p : ℚ)).toAffine.Point) = 0 from rfl,
          Units.val_mk0, alpha_zero]
      simp
    · by_cases hx : x = 0
      · subst hx
        rw [Units.val_mk0, alpha_some_zero]
        simp
      · rw [Units.val_mk0, alpha_some_ne_zero hx]
        exact even_padicValRat_of_curve hpZ hq hq_ndvd hx ((En_equation_iff (p : ℚ) x y).mp hns.1)
  let f : Set.range (alphaHom hpQ) → Q_S_2 ({p} : Finset ℕ) :=
    fun y => ⟨y.1.toMul, by obtain ⟨P, hP⟩ := y.2; exact hP ▸ hmem P⟩
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ h
    have hval : (f y₁ : SqClass) = (f y₂ : SqClass) := congrArg Subtype.val h
    exact Subtype.ext (Additive.toMul.injective hval)
  exact (Nat.card_le_card_of_injective f hf_inj).trans (card_Q_S_2_singleton_le p)

private lemma alphaDual_pos {n : ℤ} (hn : 0 < n) (Q : (EnDual (n : ℚ)).toAffine.Point) :
    0 < alphaDual (n : ℚ) Q := by
  rcases Q with _ | ⟨X, Y, hns⟩
  · exact one_pos
  · by_cases hX : X = 0
    · subst hX
      rw [alphaDual_some_zero]
      exact one_pos
    · rw [alphaDual_some_ne_zero hX]
      have hcurve : Y ^ 2 = X ^ 3 + 4 * (n : ℚ) ^ 2 * X :=
        (EnDual_equation_iff (n : ℚ) X Y).mp hns.1
      have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      have hfac : X * (X ^ 2 + 4 * (n : ℚ) ^ 2) = Y ^ 2 := by linarith
      have hpos : 0 < X ^ 2 + 4 * (n : ℚ) ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg X) (mul_pos (by norm_num) (sq_pos_of_ne_zero hnQ))
      have hX_nonneg : 0 ≤ X := by nlinarith [sq_nonneg Y]
      exact lt_of_le_of_ne hX_nonneg (Ne.symm hX)

private lemma int_of_rat_sq_eq_int {t : ℚ} {m : ℤ} (ht : t ^ 2 = (m : ℤ)) :
    ∃ W : ℤ, W ^ 2 = m := by
  have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have hQ : (t.num : ℚ) ^ 2 = (m : ℚ) * (t.den : ℚ) ^ 2 := by
    have h1 : ((t.num : ℚ) / t.den) ^ 2 = (m : ℚ) := by simpa [Rat.num_div_den] using ht
    field_simp [hden0] at h1
    linarith
  have hZ : t.num ^ 2 = m * (t.den : ℤ) ^ 2 := by exact_mod_cast hQ
  have hd1 : t.den = 1 := by
    by_contra hne
    let q := t.den.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hne
    have hq_den : q ∣ t.den := Nat.minFac_dvd t.den
    have hq_num2 : (q : ℤ) ∣ t.num ^ 2 := by
      rw [hZ]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ two_ne_zero)
        (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hq_den) 2)) m
    have hq_num : q ∣ t.num.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact Int.Prime.dvd_pow' hq_prime hq_num2
    have hq_gcd : q ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd hq_num hq_den
    rw [t.reduced] at hq_gcd
    exact hq_prime.not_dvd_one hq_gcd
  refine ⟨t.num, ?_⟩
  rw [hd1] at hZ
  simpa using hZ

private lemma dual_sqClass_int_equation {n d c : ℤ} (hn : n ≠ 0) (hd : 0 < d) (hdc : d * c = 4 * n ^ 2)
    {X Y : ℚ} (hX : X ≠ 0) (hcurve : Y ^ 2 = X ^ 3 + 4 * (n : ℚ) ^ 2 * X)
    {s : ℚ} (hs : s ≠ 0) (hXs : X = (d : ℚ) * s ^ 2) :
    ∃ W U V : ℤ, IsCoprime U V ∧ V ≠ 0 ∧ W ^ 2 = d * U ^ 4 + c * V ^ 4 := by
  let U : ℤ := s.num
  let V : ℤ := (s.den : ℤ)
  have hV0 : V ≠ 0 := Int.natCast_ne_zero.mpr s.den_nz
  have hV_Q : (V : ℚ) ≠ 0 := by exact_mod_cast hV0
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs_eq : s = (U : ℚ) / V := (Rat.num_div_den s).symm
  have hdcQ : (d : ℚ) * (c : ℚ) = 4 * (n : ℚ) ^ 2 := by exact_mod_cast hdc
  let t : ℚ := (V : ℚ) ^ 2 * Y / ((d : ℚ) * s)
  have ht_sq : t ^ 2 = (((d * U ^ 4 + c * V ^ 4 : ℤ) : ℚ)) := by
    dsimp only [t]
    field_simp [hs, hd0]
    rw [hcurve, hXs]
    have hsU : (s * (V : ℚ)) ^ 4 = (U : ℚ) ^ 4 := by
      have : s * (V : ℚ) = (U : ℚ) := by rw [hs_eq]; field_simp [hV_Q]
      rw [this]
    have heq1 : ((d : ℚ) * s ^ 2) ^ 3 + 4 * (n : ℚ) ^ 2 * ((d : ℚ) * s ^ 2) =
        ((d : ℚ) * s) ^ 2 * ((d : ℚ) * s ^ 4 + (c : ℚ)) := by
      rw [← hdcQ]
      ring
    rw [heq1]
    push_cast
    calc
      (V : ℚ) ^ 4 * (((d : ℚ) * s) ^ 2 * ((d : ℚ) * s ^ 4 + (c : ℚ)))
          = ((d : ℚ) * s) ^ 2 * ((d : ℚ) * (s * (V : ℚ)) ^ 4 + (c : ℚ) * (V : ℚ) ^ 4) := by ring
      _ = ((d : ℚ) * s) ^ 2 * ((d : ℚ) * (U : ℚ) ^ 4 + (c : ℚ) * (V : ℚ) ^ 4) := by rw [hsU]
      _ = (d : ℚ) ^ 2 * s ^ 2 * ((d : ℚ) * (U : ℚ) ^ 4 + (c : ℚ) * (V : ℚ) ^ 4) := by ring
  obtain ⟨W, hW⟩ := int_of_rat_sq_eq_int ht_sq
  have hcop : IsCoprime U V := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
    exact s.reduced
  exact ⟨W, U, V, hcop, hV0, hW⟩

end LocalTwoDescentHelpers

section ExactRankTwoAndThree

private lemma padicValRat_prime_self {p : ℕ} (hp : p.Prime) :
    padicValRat p (p : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_nat]
  simp [padicValNat.self hp.one_lt]

private lemma padicValRat_int_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (h : ¬ (p : ℤ) ∣ m) : padicValRat p (m : ℚ) = 0 := by
  rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

private lemma no_primitive_sol_n2 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * U ^ 4 + 8 * V ^ 4) : False := by
  have hW2 : (2 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 4 * V ^ 4, by linarith⟩
  have h2W : 2 ∣ W := Int.Prime.dvd_pow' Nat.prime_two hW2
  obtain ⟨W₁, rfl⟩ := h2W
  have hU_even : 2 ∣ U ^ 4 := ⟨W₁ ^ 2 - 2 * V ^ 4, by linarith⟩
  have h2U : 2 ∣ U := Int.Prime.dvd_pow' Nat.prime_two hU_even
  obtain ⟨U₁, rfl⟩ := h2U
  have hW1_eq : W₁ ^ 2 = 8 * U₁ ^ 4 + 2 * V ^ 4 := by linarith
  have hW12 : (2 : ℤ) ∣ W₁ ^ 2 := ⟨4 * U₁ ^ 4 + V ^ 4, by linarith⟩
  have h2W1 : 2 ∣ W₁ := Int.Prime.dvd_pow' Nat.prime_two hW12
  obtain ⟨W₂, rfl⟩ := h2W1
  have hV_even : 2 ∣ V ^ 4 := ⟨W₂ ^ 2 - 2 * U₁ ^ 4, by linarith⟩
  have h2V : 2 ∣ V := Int.Prime.dvd_pow' Nat.prime_two hV_even
  have h2_gcd : (2 : ℤ) ∣ Int.gcd (2 * U₁) V :=
    Int.dvd_coe_gcd ⟨U₁, rfl⟩ h2V
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h2_gcd
  omega

/-- Every point on `E'_2 : Y^2 = X^3 + 16 X` maps to `0` under `alphaDualHom`. -/
theorem alphaDualHom_2_eq_zero (Q : (EnDual 2).toAffine.Point) :
    alphaDualHom (by norm_num : (2 : ℚ) ≠ 0) Q = 0 := by
  have hpos : 0 < alphaDual 2 Q := alphaDual_pos (by norm_num : (0 : ℤ) < 2) Q
  have heven_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (padicValRat p (alphaDual 2 Q)) := by
    intro p hp hp2
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * (2 : ℤ) := by
      intro hdvd
      have hdvdN : p ∣ 4 := Int.natCast_dvd.mp hdvd
      have hdiv2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hdvdN)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv2)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 2).toAffine.Point) = 0 from rfl, alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero]; simp
      · rw [alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 2 X Y).mp hns.1)
  by_cases h2 : Even (padicValRat 2 (alphaDual 2 Q))
  · have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p (alphaDual 2 Q)) := fun p hp => by
      by_cases hp2 : p = 2
      · subst hp2; exact h2
      · exact heven_odd p hp hp2
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual 2 Q) _)) = 0
    rw [sqClass_eq_one_of_pos_even hpos (by simpa using hall)]
    rfl
  · exfalso
    let u : ℚˣ := Units.mk0 ((2 : ℚ)⁻¹ * alphaDual 2 Q)
      (mul_ne_zero (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 2 Q))
    have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr two_pos) hpos
    have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      change Even (padicValRat p ((2 : ℚ)⁻¹ * alphaDual 2 Q))
      rw [padicValRat.mul (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 2 Q), padicValRat.inv]
      by_cases hp2 : p = 2
      · subst hp2
        have hv2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat_prime_self Nat.prime_two
        rw [hv2]
        rw [Int.not_even_iff_odd] at h2
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, by omega⟩
      · have hv_2 : padicValRat p (2 : ℚ) = 0 := by
          rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) from rfl]
          exact padicValRat_int_zero_of_not_dvd fun hd =>
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd.mp hd))
        rw [hv_2, neg_zero, zero_add]
        exact heven_odd p hp hp2
    obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
    have hr0 : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr
      exact u.ne_zero hr
    have ha_eq : alphaDual 2 Q = 2 * r ^ 2 := by
      have hu_eq : (u : ℚ) = r * r := hr
      change (2 : ℚ)⁻¹ * alphaDual 2 Q = r * r at hu_eq
      linarith
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 2).toAffine.Point) = 0 from rfl, alphaDual_zero] at ha_eq
      exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
    · by_cases hX : X = 0
      · subst hX
        rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        have hcurve := (EnDual_equation_iff 2 X Y).mp hns.1
        obtain ⟨W, U, V, hcop, _, heq⟩ :=
          dual_sqClass_int_equation (n := 2) (d := 2) (c := 8)
            (by norm_num) (by norm_num) (by norm_num) hX hcurve hr0 ha_eq
        exact no_primitive_sol_n2 hcop heq

/-- **`mwRank 2 = 0`**: exact Mordell–Weil rank of `E_2 : y^2 = x^3 - 4 x` is `0`. -/
theorem mwRank_2_eq_zero : mwRank 2 = 0 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (2 : ℚ) ≠ 0))) ≤ 4 :=
    card_range_alphaHom_prime_le_four Nat.prime_two
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (2 : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom (by norm_num : (2 : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext ((alphaDualHom_2_eq_zero Q₁).trans (alphaDualHom_2_eq_zero Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hq : Nat.card ((En (2 : ℚ)).toAffine.Point ⧸ doubleSubgroup (2 : ℚ)) ≤ 4 := by
    calc
      Nat.card ((En (2 : ℚ)).toAffine.Point ⧸ doubleSubgroup (2 : ℚ))
          ≤ Nat.card (Set.range (alphaHom (by norm_num : (2 : ℚ) ≠ 0))) *
            Nat.card (Set.range (alphaDualHom (by norm_num : (2 : ℚ) ≠ 0))) :=
          card_quot_doubleSubgroup_le 2 (by norm_num)
      _ ≤ 4 * 1 := Nat.mul_le_mul h1 h2
      _ = 4 := mul_one 4
  exact mwRank_eq_zero_of_card_quot_le_four (by norm_num) hq

private lemma no_primitive_sol_n3_d2 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * U ^ 4 + 18 * V ^ 4) : False := by
  have hmod1 : (W : ZMod 3) ^ 2 = 2 * (U : ZMod 3) ^ 4 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) heq
    push_cast at this
    have h18 : (18 : ZMod 3) = 0 := by decide
    rw [h18, zero_mul, add_zero] at this
    exact this
  have hWU : (W : ZMod 3) = 0 ∧ (U : ZMod 3) = 0 :=
    (by decide : ∀ w u : ZMod 3, w ^ 2 = 2 * u ^ 4 → w = 0 ∧ u = 0) _ _ hmod1
  have h3W : (3 : ℤ) ∣ W := (ZMod.intCast_zmod_eq_zero_iff_dvd W 3).mp hWU.1
  have h3U : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hWU.2
  obtain ⟨W₁, rfl⟩ := h3W
  obtain ⟨U₁, rfl⟩ := h3U
  have heq1 : W₁ ^ 2 = 18 * U₁ ^ 4 + 2 * V ^ 4 := by linarith
  have hmod2 : (W₁ : ZMod 3) ^ 2 = 2 * (V : ZMod 3) ^ 4 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) heq1
    push_cast at this
    have h18 : (18 : ZMod 3) = 0 := by decide
    rw [h18, zero_mul, zero_add] at this
    exact this
  have hWV : (W₁ : ZMod 3) = 0 ∧ (V : ZMod 3) = 0 :=
    (by decide : ∀ w u : ZMod 3, w ^ 2 = 2 * u ^ 4 → w = 0 ∧ u = 0) _ _ hmod2
  have h3V : (3 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 3).mp hWV.2
  have h3gcd : (3 : ℤ) ∣ Int.gcd (3 * U₁) V := Int.dvd_coe_gcd ⟨U₁, rfl⟩ h3V
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h3gcd
  omega

private lemma no_primitive_sol_n3_d3 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 3 * U ^ 4 + 12 * V ^ 4) : False := by
  have hW2 : (3 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 4 * V ^ 4, by linarith⟩
  have h3W : (3 : ℤ) ∣ W := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) hW2
  obtain ⟨W₁, rfl⟩ := h3W
  have heq1 : 3 * W₁ ^ 2 = U ^ 4 + 4 * V ^ 4 := by linarith
  have hmod : (U : ZMod 3) ^ 4 + (V : ZMod 3) ^ 4 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) heq1
    push_cast at this
    have h3 : (3 : ZMod 3) = 0 := by decide
    have h4 : (4 : ZMod 3) = 1 := by decide
    rw [h3, zero_mul, h4, one_mul] at this
    exact this.symm
  have hUV : (U : ZMod 3) = 0 ∧ (V : ZMod 3) = 0 :=
    (by decide : ∀ u v : ZMod 3, u ^ 4 + v ^ 4 = 0 → u = 0 ∧ v = 0) _ _ hmod
  have h3U : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hUV.1
  have h3V : (3 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 3).mp hUV.2
  have h3gcd : (3 : ℤ) ∣ Int.gcd U V := Int.dvd_coe_gcd h3U h3V
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h3gcd
  omega

private lemma no_primitive_sol_n3_d6 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 6 * U ^ 4 + 6 * V ^ 4) : False := by
  have hW2 : (3 : ℤ) ∣ W ^ 2 := ⟨2 * U ^ 4 + 2 * V ^ 4, by linarith⟩
  have h3W : (3 : ℤ) ∣ W := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) hW2
  obtain ⟨W₁, rfl⟩ := h3W
  have heq1 : 3 * W₁ ^ 2 = 2 * (U ^ 4 + V ^ 4) := by linarith
  have hmod : 2 * ((U : ZMod 3) ^ 4 + (V : ZMod 3) ^ 4) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) heq1
    push_cast at this
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul] at this
    exact this.symm
  have hUV : (U : ZMod 3) = 0 ∧ (V : ZMod 3) = 0 := by
    have h : ∀ u v : ZMod 3, 2 * (u ^ 4 + v ^ 4) = 0 → u = 0 ∧ v = 0 := by decide
    exact h (U : ZMod 3) (V : ZMod 3) hmod
  have h3U : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hUV.1
  have h3V : (3 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 3).mp hUV.2
  have h3gcd : (3 : ℤ) ∣ Int.gcd U V := Int.dvd_coe_gcd h3U h3V
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h3gcd
  omega

/-- Every point on `E'_3 : Y^2 = X^3 + 36 X` maps to `0` under `alphaDualHom`. -/
theorem alphaDualHom_3_eq_zero (Q : (EnDual 3).toAffine.Point) :
    alphaDualHom (by norm_num : (3 : ℚ) ≠ 0) Q = 0 := by
  have hpos : 0 < alphaDual 3 Q := alphaDual_pos (by norm_num : (0 : ℤ) < 3) Q
  have heven_outside : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
      Even (padicValRat p (alphaDual 3 Q)) := by
    intro p hp hp2 hp3
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * (3 : ℤ) := by
      intro hdvd
      have hdvdN : p ∣ 2 * 3 := Int.natCast_dvd.mp hdvd
      rcases hp.dvd_mul.mp hdvdN with h2 | h3
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 3).toAffine.Point) = 0 from rfl, alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero]; simp
      · rw [alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 3 X Y).mp hns.1)
  let a2 : ℕ := if Even (padicValRat 2 (alphaDual 3 Q)) then 1 else 2
  let a3 : ℕ := if Even (padicValRat 3 (alphaDual 3 Q)) then 1 else 3
  let d : ℕ := a2 * a3
  have hd_pos : (0 : ℚ) < d := by
    dsimp only [d, a2, a3]
    split_ifs <;> norm_num
  have hd_ne0 : (d : ℚ) ≠ 0 := hd_pos.ne'
  let u : ℚˣ := Units.mk0 ((d : ℚ)⁻¹ * alphaDual 3 Q)
    (mul_ne_zero (inv_ne_zero hd_ne0) (alphaDual_ne_zero 3 Q))
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr hd_pos) hpos
  have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((d : ℚ)⁻¹ * alphaDual 3 Q))
    rw [padicValRat.mul (inv_ne_zero hd_ne0) (alphaDual_ne_zero 3 Q), padicValRat.inv]
    have h2_2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat_prime_self Nat.prime_two
    have h3_3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat_prime_self (by decide)
    have h2_3 : padicValRat 2 (3 : ℚ) = 0 :=
      padicValRat_int_zero_of_not_dvd (by decide : ¬ (2 : ℤ) ∣ 3)
    have h3_2 : padicValRat 3 (2 : ℚ) = 0 :=
      padicValRat_int_zero_of_not_dvd (by decide : ¬ (3 : ℤ) ∣ 2)
    by_cases hp2 : p = 2
    · subst hp2
      have hv_d : padicValRat 2 (d : ℚ) = if Even (padicValRat 2 (alphaDual 3 Q)) then 0 else 1 := by
        dsimp only [d, a2, a3]
        split_ifs
        · simp
        · simp [h2_3]
        · simp [h2_2]
        · have h23 : ((2 * 3 : ℕ) : ℚ) = (2 : ℚ) * (3 : ℚ) := by norm_num
          rw [h23, padicValRat.mul two_ne_zero (by norm_num), h2_2, h2_3, add_zero]
      rw [hv_d]
      split_ifs with h2
      · simpa using h2
      · rw [Int.not_even_iff_odd] at h2
        obtain ⟨k, hk⟩ := h2
        exact ⟨k, by omega⟩
    · by_cases hp3 : p = 3
      · subst hp3
        have hv_d : padicValRat 3 (d : ℚ) = if Even (padicValRat 3 (alphaDual 3 Q)) then 0 else 1 := by
          dsimp only [d, a2, a3]
          split_ifs
          · simp
          · simp [h3_3]
          · simp [h3_2]
          · have h23 : ((2 * 3 : ℕ) : ℚ) = (2 : ℚ) * (3 : ℚ) := by norm_num
            rw [h23, padicValRat.mul two_ne_zero (by norm_num), h3_2, h3_3, zero_add]
        rw [hv_d]
        split_ifs with h3
        · simpa using h3
        · rw [Int.not_even_iff_odd] at h3
          obtain ⟨k, hk⟩ := h3
          exact ⟨k, by omega⟩
      · have hv_d : padicValRat p (d : ℚ) = 0 := by
          rw [← Int.cast_natCast d]
          apply padicValRat_int_zero_of_not_dvd
          intro hdvd
          have hdvdN : p ∣ d := Int.natCast_dvd.mp hdvd
          dsimp only [d, a2, a3] at hdvdN
          split_ifs at hdvdN
          all_goals
            rcases hp.dvd_mul.mp hdvdN with h2 | h3
            · first | exact hp.not_dvd_one h2 | exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
            · first | exact hp.not_dvd_one h3 | exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
        rw [hv_d, neg_zero, zero_add]
        exact heven_outside p hp hp2 hp3
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact u.ne_zero hr
  have ha_eq : alphaDual 3 Q = (d : ℚ) * r ^ 2 := by
    have hu_eq : (u : ℚ) = r * r := hr
    change (d : ℚ)⁻¹ * alphaDual 3 Q = r * r at hu_eq
    calc
      alphaDual 3 Q = (d : ℚ) * ((d : ℚ)⁻¹ * alphaDual 3 Q) := by field_simp [hd_ne0]
      _ = (d : ℚ) * (r * r) := by rw [hu_eq]
      _ = (d : ℚ) * r ^ 2 := by ring
  by_cases h2 : Even (padicValRat 2 (alphaDual 3 Q)) <;>
    by_cases h3 : Even (padicValRat 3 (alphaDual 3 Q))
  · have hd1 : d = 1 := by simp [d, a2, a3, h2, h3]
    rw [hd1] at ha_eq
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual 3 Q) _)) = 0
    have hmk : (QuotientGroup.mk (Units.mk0 (alphaDual 3 Q) (alphaDual_ne_zero 3 Q)) : SqClass) = 1 := by
      rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff, Units.val_mk0]
      exact ⟨r, hr0, by simpa using ha_eq⟩
    rw [hmk]; rfl
  · exfalso
    have hd3 : d = 3 := by simp [d, a2, a3, h2, h3]
    rw [hd3] at ha_eq
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 3).toAffine.Point) = 0 from rfl, alphaDual_zero] at ha_eq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 3) (c := 1) (by decide) (by decide)
        one_ne_zero (by norm_num) ⟨r, hr0, ha_eq⟩
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 3) (c := 1) (by decide) (by decide)
          one_ne_zero (by norm_num) ⟨r, hr0, ha_eq⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, _, heq⟩ :=
          dual_sqClass_int_equation (n := 3) (d := 3) (c := 12)
            (by norm_num) (by norm_num) (by norm_num) hX ((EnDual_equation_iff 3 X Y).mp hns.1) hr0
            (by simpa using ha_eq)
        exact no_primitive_sol_n3_d3 hcop heq
  · exfalso
    have hd2 : d = 2 := by simp [d, a2, a3, h2, h3]
    rw [hd2] at ha_eq
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 3).toAffine.Point) = 0 from rfl, alphaDual_zero] at ha_eq
      exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; push_cast at ha_eq ⊢; linarith⟩
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; push_cast at ha_eq ⊢; linarith⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, _, heq⟩ :=
          dual_sqClass_int_equation (n := 3) (d := 2) (c := 18)
            (by norm_num) (by norm_num) (by norm_num) hX ((EnDual_equation_iff 3 X Y).mp hns.1) hr0
            (by simpa using ha_eq)
        exact no_primitive_sol_n3_d2 hcop heq
  · exfalso
    have hd6 : d = 6 := by simp [d, a2, a3, h2, h3]
    rw [hd6] at ha_eq
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual 3).toAffine.Point) = 0 from rfl, alphaDual_zero] at ha_eq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 3) (c := 2) (by decide) (by decide)
        one_ne_zero (by norm_num) ⟨r, hr0, ha_eq⟩
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 3) (c := 2) (by decide) (by decide)
          one_ne_zero (by norm_num) ⟨r, hr0, ha_eq⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, _, heq⟩ :=
          dual_sqClass_int_equation (n := 3) (d := 6) (c := 6)
            (by norm_num) (by norm_num) (by norm_num) hX ((EnDual_equation_iff 3 X Y).mp hns.1) hr0
            (by simpa using ha_eq)
        exact no_primitive_sol_n3_d6 hcop heq

/-- **`mwRank 3 = 0`**: exact Mordell–Weil rank of `E_3 : y^2 = x^3 - 9 x` is `0`. -/
theorem mwRank_3_eq_zero : mwRank 3 = 0 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (3 : ℚ) ≠ 0))) ≤ 4 :=
    card_range_alphaHom_prime_le_four (by decide)
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (3 : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom (by norm_num : (3 : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext ((alphaDualHom_3_eq_zero Q₁).trans (alphaDualHom_3_eq_zero Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hq : Nat.card ((En (3 : ℚ)).toAffine.Point ⧸ doubleSubgroup (3 : ℚ)) ≤ 4 := by
    calc
      Nat.card ((En (3 : ℚ)).toAffine.Point ⧸ doubleSubgroup (3 : ℚ))
          ≤ Nat.card (Set.range (alphaHom (by norm_num : (3 : ℚ) ≠ 0))) *
            Nat.card (Set.range (alphaDualHom (by norm_num : (3 : ℚ) ≠ 0))) :=
          card_quot_doubleSubgroup_le 3 (by norm_num)
      _ ≤ 4 * 1 := Nat.mul_le_mul h1 h2
      _ = 4 := mul_one 4
  exact mwRank_eq_zero_of_card_quot_le_four (by norm_num) hq

end ExactRankTwoAndThree

section NoOddTorsionAndNonCongruence

private lemma padicValRat_int_nonneg {p : ℕ} [Fact p.Prime] (n : ℤ) :
    0 ≤ padicValRat p (n : ℚ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [padicValRat.of_int_multiplicity]
    exact Nat.cast_nonneg _

private lemma padicValRat_ge_of_add {p : ℕ} [Fact p.Prime] {a b : ℚ} {k : ℤ}
    (ha : a = 0 ∨ k ≤ padicValRat p a) (hb : b = 0 ∨ k ≤ padicValRat p b) :
    a + b = 0 ∨ k ≤ padicValRat p (a + b) := by
  by_cases ha0 : a = 0
  · simpa [ha0] using hb
  · by_cases hb0 : b = 0
    · simpa [hb0] using ha
    · by_cases hab : a + b = 0
      · left; exact hab
      · right
        exact le_trans (le_min (ha.resolve_left ha0) (hb.resolve_left hb0))
          (padicValRat.min_le_padicValRat_add hab)

private lemma padicValRat_ge_of_sub {p : ℕ} [Fact p.Prime] {a b : ℚ} {k : ℤ}
    (ha : a = 0 ∨ k ≤ padicValRat p a) (hb : b = 0 ∨ k ≤ padicValRat p b) :
    a - b = 0 ∨ k ≤ padicValRat p (a - b) := by
  rw [sub_eq_add_neg]
  apply padicValRat_ge_of_add ha
  rcases hb with rfl | hb'
  · left; simp
  · right; simpa [padicValRat.neg] using hb'

private lemma padicValRat_ge_of_mul {p : ℕ} [Fact p.Prime] {a b : ℚ} {k l : ℤ}
    (ha : a = 0 ∨ k ≤ padicValRat p a) (hb : b = 0 ∨ l ≤ padicValRat p b) :
    a * b = 0 ∨ k + l ≤ padicValRat p (a * b) := by
  by_cases ha0 : a = 0
  · left; simp [ha0]
  · by_cases hb0 : b = 0
    · left; simp [hb0]
    · right
      rw [padicValRat.mul ha0 hb0]
      exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)

private lemma padicValRat_ge_of_zmul {p : ℕ} [Fact p.Prime] {c : ℤ} {a : ℚ} {k : ℤ}
    (ha : a = 0 ∨ k ≤ padicValRat p a) :
    (c : ℚ) * a = 0 ∨ k ≤ padicValRat p ((c : ℚ) * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · by_cases ha0 : a = 0
    · left; simp [ha0]
    · right
      rw [padicValRat.mul (Int.cast_ne_zero.mpr hc) ha0]
      linarith [padicValRat_int_nonneg (p := p) c, ha.resolve_left ha0]

private lemma padicValRat_one_add_of_pos {p : ℕ} [Fact p.Prime] {u : ℚ}
    (hu : u = 0 ∨ 1 ≤ padicValRat p u) :
    1 + u ≠ 0 ∧ padicValRat p (1 + u) = 0 := by
  rcases hu with rfl | hu1
  · simp
  · have hu0 : u ≠ 0 := by
      intro h0; rw [h0, padicValRat.zero] at hu1; omega
    have hne : 1 + u ≠ 0 := by
      intro h0
      have hu_neg : u = -1 := by linarith
      rw [hu_neg, padicValRat.neg, padicValRat.one] at hu1
      omega
    have hlt : padicValRat p (1 : ℚ) < padicValRat p u := by
      rw [padicValRat.one]
      omega
    exact ⟨hne, by simpa using padicValRat.add_eq_of_lt hne one_ne_zero hu0 hlt⟩

private lemma neg_padicValRat_curve {n : ℤ} {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx_neg : padicValRat p x < 0) (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    ∃ r : ℤ, 1 ≤ r ∧ x ≠ 0 ∧ y ≠ 0 ∧
      padicValRat p x = -(2 * r) ∧ padicValRat p y = -(3 * r) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, padicValRat.zero] at hx_neg; omega
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hcurve
    have hfac : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | hdiff
    · exact hx0 rfl
    · have hx2 : x ^ 2 = (n : ℚ) ^ 2 := sub_eq_zero.mp hdiff
      have hv := congrArg (padicValRat p) hx2
      rw [padicValRat.pow, padicValRat.pow] at hv
      have hvn := padicValRat_int_nonneg (p := p) n
      omega
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hval_y : padicValRat p (y ^ 2) = 3 * padicValRat p x := by
    by_cases hn0 : n = 0
    · rw [hcurve, hn0]
      simp [padicValRat.pow]
    · have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      have hvn := padicValRat_int_nonneg (p := p) n
      have hlt : padicValRat p (x ^ 3) < padicValRat p (-((n : ℚ) ^ 2 * x)) := by
        rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hnQ) hx0, padicValRat.pow,
            padicValRat.pow]
        push_cast
        linarith
      have hsum : x ^ 3 + -((n : ℚ) ^ 2 * x) ≠ 0 := by
        rw [← sub_eq_add_neg, ← hcurve]; exact hy2
      calc
        padicValRat p (y ^ 2) = padicValRat p (x ^ 3 + -((n : ℚ) ^ 2 * x)) := by
            rw [hcurve, sub_eq_add_neg]
        _ = padicValRat p (x ^ 3) :=
            padicValRat.add_eq_of_lt hsum (pow_ne_zero 3 hx0)
              (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hnQ) hx0)) hlt
        _ = 3 * padicValRat p x := by simp
  rw [padicValRat.pow] at hval_y
  have heven : Even (padicValRat p x) := ⟨padicValRat p y - padicValRat p x, by omega⟩
  obtain ⟨m, hm⟩ := heven
  refine ⟨-m, by omega, hx0, hy0, by omega, by omega⟩

private lemma addX_two_torsion_padic_nonneg {n : ℤ} {p : ℕ} [Fact p.Prime]
    {x_T x₂ y₂ : ℚ} (hxT : 0 ≤ padicValRat p x_T) (hcurveT : x_T = 0 ∨ x_T ^ 2 = (n : ℚ) ^ 2)
    (hx₂ : padicValRat p x₂ < 0) (hcurve₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂) :
    0 ≤ padicValRat p ((En (n : ℚ)).toAffine.addX x_T x₂
      ((En (n : ℚ)).toAffine.slope x_T x₂ 0 (-y₂))) := by
  have hx_ne : x_T ≠ x₂ := fun h => by rw [h] at hxT; omega
  have hdiff_ne : x₂ - x_T ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hden_val : padicValRat p (x₂ - x_T) = padicValRat p x₂ := by
    by_cases hxT0 : x_T = 0
    · simp [hxT0]
    · have hlt : padicValRat p x₂ < padicValRat p (-x_T) := by
        rw [padicValRat.neg]; omega
      rw [sub_eq_add_neg]
      exact padicValRat.add_eq_of_lt (by simpa [sub_eq_add_neg] using hdiff_ne)
        (fun h => by rw [h, padicValRat.zero] at hx₂; omega) (neg_ne_zero.mpr hxT0) hlt
  have haddX_eq : (En (n : ℚ)).toAffine.addX x_T x₂
      ((En (n : ℚ)).toAffine.slope x_T x₂ 0 (-y₂)) =
      (x_T * x₂ ^ 2 + (x_T ^ 2 - (n : ℚ) ^ 2) * x₂ - x_T ^ 3) / (x₂ - x_T) ^ 2 := by
    have hT0 : x_T ^ 3 - (n : ℚ) ^ 2 * x_T = 0 := by
      rcases hcurveT with rfl | hsq
      · ring
      · rw [show x_T ^ 3 = x_T * x_T ^ 2 by ring, hsq]; ring
    simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, hx_ne, ↓reduceIte]
    have hx_ne' : x_T - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
    field_simp [hdiff_ne, hx_ne']
    rw [show (x_T - x₂) ^ 2 = (x₂ - x_T) ^ 2 by ring]
    have hLHS : ((0 - -y₂) * (0 - -y₂ + 0 * (x_T - x₂)) - 0 * (x₂ - x_T) ^ 2 - x_T * (x₂ - x_T) ^ 2 - x₂ * (x₂ - x_T) ^ 2) *
        (x₂ - x_T) ^ 2 = (x₂ - x_T) ^ 2 * (y₂ ^ 2 - x_T * (x₂ - x_T) ^ 2 - x₂ * (x₂ - x_T) ^ 2) := by ring
    rw [hLHS, hcurve₂]
    ring
  rw [haddX_eq]
  set num := x_T * x₂ ^ 2 + (x_T ^ 2 - (n : ℚ) ^ 2) * x₂ - x_T ^ 3
  by_cases hnum0 : num = 0
  · rw [hnum0, zero_div, padicValRat.zero]
  · have h1 : x_T * x₂ ^ 2 = 0 ∨ 2 * padicValRat p x₂ ≤ padicValRat p (x_T * x₂ ^ 2) := by
      by_cases hxT0 : x_T = 0
      · left; simp [hxT0]
      · right
        have hx20 : x₂ ≠ 0 := fun h => by rw [h, padicValRat.zero] at hx₂; omega
        rw [padicValRat.mul hxT0 (pow_ne_zero 2 hx20), padicValRat.pow]
        omega
    have h2 : (x_T ^ 2 - (n : ℚ) ^ 2) * x₂ = 0 ∨
        2 * padicValRat p x₂ ≤ padicValRat p ((x_T ^ 2 - (n : ℚ) ^ 2) * x₂) := by
      have hxTsq : x_T ^ 2 = 0 ∨ (0 : ℤ) ≤ padicValRat p (x_T ^ 2) := by
        by_cases hxT0 : x_T = 0
        · left; simp [hxT0]
        · right; rw [padicValRat.pow]; push_cast; omega
      have hnsq : (n : ℚ) ^ 2 = 0 ∨ (0 : ℤ) ≤ padicValRat p ((n : ℚ) ^ 2) := by
        by_cases hn0 : n = 0
        · left; simp [hn0]
        · right; rw [padicValRat.pow]; push_cast; linarith [padicValRat_int_nonneg (p := p) n]
      have hsub : x_T ^ 2 - (n : ℚ) ^ 2 = 0 ∨ (0 : ℤ) ≤ padicValRat p (x_T ^ 2 - (n : ℚ) ^ 2) :=
        padicValRat_ge_of_sub hxTsq hnsq
      have hmul := padicValRat_ge_of_mul hsub (Or.inr (by omega : 2 * padicValRat p x₂ ≤ padicValRat p x₂))
      simpa using hmul
    have h3 : x_T ^ 3 = 0 ∨ 2 * padicValRat p x₂ ≤ padicValRat p (x_T ^ 3) := by
      by_cases hxT0 : x_T = 0
      · left; simp [hxT0]
      · right; rw [padicValRat.pow]; omega
    have hnum_ge : 2 * padicValRat p x₂ ≤ padicValRat p num := by
      have htot := padicValRat_ge_of_sub (padicValRat_ge_of_add h1 h2) h3
      exact htot.resolve_left hnum0
    rw [padicValRat.div hnum0 (pow_ne_zero 2 hdiff_ne), padicValRat.pow, hden_val]
    omega

private def formalT (n : ℚ) : (En n).toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => if y = 0 then 0 else x / y

private lemma formalT_neg (n : ℚ) (P : (En n).toAffine.Point) :
    formalT n (-P) = -formalT n P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change formalT n (-0) = -formalT n 0
    simp [formalT]
  · have hyneg : (En n).toAffine.negY x y = -y := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [formalT, hyneg, neg_eq_zero]
    split_ifs <;> ring

private lemma vieta_s_identity_of_collinear {n x₁ y₁ x₂ y₂ x₃ y₃ lam nu : ℚ}
    (hy₁0 : y₁ ≠ 0) (hy₂0 : y₂ ≠ 0) (hy₃0 : y₃ ≠ 0) (hnu0 : nu ≠ 0)
    (hL1 : y₁ = lam * x₁ + nu) (hL2 : y₂ = lam * x₂ + nu) (hL3 : -y₃ = lam * x₃ + nu)
    (he1 : x₁ + x₂ + x₃ = lam ^ 2)
    (he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * lam * nu + n ^ 2))
    (he3 : x₁ * x₂ * x₃ = nu ^ 2) :
    let α := -lam / nu
    let β := 1 / nu
    1 - n ^ 2 * α ^ 2 ≠ 0 →
      x₃ / y₃ - (x₁ / y₁ + x₂ / y₂) = -(2 * n ^ 2 * α * β / (1 - n ^ 2 * α ^ 2)) := by
  intro α β hden
  have hden_nu : nu ^ 2 - n ^ 2 * lam ^ 2 ≠ 0 := by
    intro h0
    apply hden
    dsimp only [α]
    field_simp [hnu0]
    rw [h0, mul_zero]
  dsimp only [α, β]
  have hnum : x₁ * y₂ * (-y₃) + x₂ * y₁ * (-y₃) + x₃ * y₁ * y₂ = -2 * n ^ 2 * lam * nu := by
    rw [hL1, hL2, hL3]
    linear_combination 3 * lam ^ 2 * he3 + 2 * lam * nu * he2 + nu ^ 2 * he1
  have hden_y : y₁ * y₂ * (-y₃) = nu * (nu ^ 2 - n ^ 2 * lam ^ 2) := by
    rw [hL1, hL2, hL3]
    linear_combination lam ^ 3 * he3 + lam ^ 2 * nu * he2 + lam * nu ^ 2 * he1
  have h1 : x₃ * y₁ * y₂ - (x₁ * y₂ * y₃ + x₂ * y₁ * y₃) = -2 * n ^ 2 * lam * nu := by
    linear_combination hnum
  have h2 : y₁ * y₂ * y₃ = -(nu * (nu ^ 2 - n ^ 2 * lam ^ 2)) := by
    linear_combination -hden_y
  have hclear : (x₃ * y₁ * y₂ - (x₁ * y₂ * y₃ + x₂ * y₁ * y₃)) * (nu ^ 2 - n ^ 2 * lam ^ 2) =
      2 * n ^ 2 * lam * (y₁ * y₂ * y₃) := by
    rw [h1, h2]
    ring
  field_simp [hy₁0, hy₂0, hy₃0, hnu0, hden, hden_nu]
  linear_combination hclear

private lemma formalGroup_add_step {n : ℤ} (hn : n ≠ 0) {p : ℕ} [Fact p.Prime] {r : ℤ}
    (hr : 1 ≤ r) {P₁ P₂ : (En (n : ℚ)).toAffine.Point} {x₁ y₁ x₂ y₂ : ℚ}
    {h₁ : (En (n : ℚ)).toAffine.Nonsingular x₁ y₁}
    {h₂ : (En (n : ℚ)).toAffine.Nonsingular x₂ y₂}
    (hP₁ : P₁ = .some x₁ y₁ h₁) (hP₂ : P₂ = .some x₂ y₂ h₂)
    (hr₁_le : padicValRat p x₁ ≤ -(2 * r)) (hr₂_le : padicValRat p x₂ ≤ -(2 * r))
    (hne0 : P₁ + P₂ ≠ 0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : (En (n : ℚ)).toAffine.Nonsingular x₃ y₃),
      P₁ + P₂ = .some x₃ y₃ h₃ ∧
      padicValRat p x₃ ≤ -(2 * r) ∧
      (formalT (n : ℚ) (P₁ + P₂) - (formalT (n : ℚ) P₁ + formalT (n : ℚ) P₂) = 0 ∨
        r + 4 ≤ padicValRat p (formalT (n : ℚ) (P₁ + P₂) - (formalT (n : ℚ) P₁ + formalT (n : ℚ) P₂))) := by
  subst hP₁ hP₂
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hx₁_neg : padicValRat p x₁ < 0 := by omega
  have hx₂_neg : padicValRat p x₂ < 0 := by omega
  have hc₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁ := (En_equation_iff (n : ℚ) x₁ y₁).mp h₁.1
  have hc₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂ := (En_equation_iff (n : ℚ) x₂ y₂).mp h₂.1
  obtain ⟨r₁, hr₁, hx₁0, hy₁0, hvx₁, hvy₁⟩ := neg_padicValRat_curve hx₁_neg hc₁
  obtain ⟨r₂, hr₂, hx₂0, hy₂0, hvx₂, hvy₂⟩ := neg_padicValRat_curve hx₂_neg hc₂
  have hr_le₁ : r ≤ r₁ := by omega
  have hr_le₂ : r ≤ r₂ := by omega
  have hnot2T : (Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (En (n : ℚ)).toAffine.Point) +
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) ≠ 0 := by
    intro hT2
    have hP1_eq : (Affine.Point.some x₁ y₁ h₁ : (En (n : ℚ)).toAffine.Point) =
        (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) + (-.some x₂ y₂ h₂) := by abel
    rcases hT : (Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (En (n : ℚ)).toAffine.Point) with
      _ | ⟨x_T, y_T, h_T⟩
    · exact hne0 hT
    · rw [hT] at hT2
      have hyT : y_T = 0 := by
        by_contra hyT0
        have hy_negT : y_T ≠ (En (n : ℚ)).toAffine.negY x_T y_T := by
          simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
          intro h0; apply hyT0; linarith
        have hbad : (Affine.Point.some x_T y_T h_T + .some x_T y_T h_T : (En (n : ℚ)).toAffine.Point) = _ :=
          WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_negT
        rw [hT2] at hbad; cases hbad
      have hxT_eq : x_T = 0 ∨ x_T ^ 2 = (n : ℚ) ^ 2 := by
        have hcT := (En_equation_iff (n : ℚ) x_T y_T).mp h_T.1
        rw [hyT, zero_pow two_ne_zero] at hcT
        have hfac : x_T * (x_T ^ 2 - (n : ℚ) ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hxT0 | hdiff
        · exact Or.inl hxT0
        · exact Or.inr (sub_eq_zero.mp hdiff)
      have hxT_nonneg : 0 ≤ padicValRat p x_T := by
        rcases hxT_eq with rfl | hx2n2
        · simp
        · by_cases hxT0 : x_T = 0
          · simp [hxT0]
          · have hv := congrArg (padicValRat p) hx2n2
            rw [padicValRat.pow, padicValRat.pow] at hv
            have hvn := padicValRat_int_nonneg (p := p) n
            push_cast at hv
            linarith
      have hx_ne : x_T ≠ x₂ := fun heq => by rw [heq] at hxT_nonneg; omega
      have hneg_eq : -(Affine.Point.some x₂ y₂ h₂ : (En (n : ℚ)).toAffine.Point) =
          .some x₂ (-y₂) (En_nonsingular_of_eq hnQ (by linarith [hc₂])) := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [hT, hneg_eq, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
          WeierstrassCurve.Affine.Point.some.injEq] at hP1_eq
      have hadd_x := hP1_eq.1
      rw [hyT] at hadd_x
      have hge := addX_two_torsion_padic_nonneg (n := n) (p := p) (x_T := x_T)
        hxT_nonneg hxT_eq hx₂_neg hc₂
      rw [← hadd_x] at hge
      omega
  rcases hsum : (Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (En (n : ℚ)).toAffine.Point) with
    _ | ⟨x₃, y₃, h₃⟩
  · exact absurd hsum hne0
  have hy₃0 : y₃ ≠ 0 := by
    intro hy0
    apply hnot2T
    rw [hsum]
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy0]
  have hx₃0 : x₃ ≠ 0 := by
    intro hx0
    apply hy₃0
    have hc3 := (En_equation_iff (n : ℚ) x₃ y₃).mp h₃.1
    rw [hx0] at hc3
    exact sq_eq_zero_iff.mp (by linarith)
  have hc₃ : y₃ ^ 2 = x₃ ^ 3 - (n : ℚ) ^ 2 * x₃ := (En_equation_iff (n : ℚ) x₃ y₃).mp h₃.1
  let s₁ := x₁ / y₁; let w₁ := 1 / y₁
  let s₂ := x₂ / y₂; let w₂ := 1 / y₂
  let s₃ := x₃ / y₃; let w₃ := 1 / y₃
  have hs₁_val : padicValRat p s₁ = r₁ := by
    dsimp only [s₁]; rw [padicValRat.div hx₁0 hy₁0, hvx₁, hvy₁]; omega
  have hs₂_val : padicValRat p s₂ = r₂ := by
    dsimp only [s₂]; rw [padicValRat.div hx₂0 hy₂0, hvx₂, hvy₂]; omega
  have hw₁_val : padicValRat p w₁ = 3 * r₁ := by
    dsimp only [w₁]; rw [padicValRat.div one_ne_zero hy₁0, padicValRat.one, hvy₁]; omega
  have hw₂_val : padicValRat p w₂ = 3 * r₂ := by
    dsimp only [w₂]; rw [padicValRat.div one_ne_zero hy₂0, padicValRat.one, hvy₂]; omega
  have hw₁_eq : w₁ = s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2 := by
    dsimp only [s₁, w₁]; field_simp [hy₁0]; linear_combination hc₁
  have hw₂_eq : w₂ = s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2 := by
    dsimp only [s₂, w₂]; field_simp [hy₂0]; linear_combination hc₂
  have hw₃_eq : w₃ = s₃ ^ 3 - (n : ℚ) ^ 2 * s₃ * w₃ ^ 2 := by
    dsimp only [s₃, w₃]; field_simp [hy₃0]; linear_combination hc₃
  have hT₁_eq : formalT (n : ℚ) (.some x₁ y₁ h₁) = s₁ := by simp [formalT, hy₁0, s₁]
  have hT₂_eq : formalT (n : ℚ) (.some x₂ y₂ h₂) = s₂ := by simp [formalT, hy₂0, s₂]
  have hT₃_eq : formalT (n : ℚ) (.some x₃ y₃ h₃) = s₃ := by simp [formalT, hy₃0, s₃]
  have hs₁_ge : r ≤ padicValRat p s₁ := by omega
  have hs₂_ge : r ≤ padicValRat p s₂ := by omega
  have hw₁_ge : 3 * r ≤ padicValRat p w₁ := by omega
  have hw₂_ge : 3 * r ≤ padicValRat p w₂ := by omega
  have hn2_ge : (n : ℚ) ^ 2 = 0 ∨ 0 ≤ padicValRat p ((n : ℚ) ^ 2) := by
    right; rw [padicValRat.pow]; push_cast; linarith [padicValRat_int_nonneg (p := p) n]
  have hvieta : ∃ α β : ℚ,
      (α = 0 ∨ 2 * r ≤ padicValRat p α) ∧
      (β = 0 ∨ 3 * r ≤ padicValRat p β) ∧
      w₃ = α * s₃ - β ∧
      (s₃ - (s₁ + s₂) = 0 ∨ 5 * r ≤ padicValRat p (s₃ - (s₁ + s₂))) := by
    have finish_from_alpha_beta : ∀ (α β lam nu : ℚ),
        (α = 0 ∨ 2 * r ≤ padicValRat p α) →
        (β = 0 ∨ 3 * r ≤ padicValRat p β) →
        nu ≠ 0 → α = -lam / nu → β = 1 / nu →
        y₁ = lam * x₁ + nu → y₂ = lam * x₂ + nu → -y₃ = lam * x₃ + nu →
        x₁ + x₂ + x₃ = lam ^ 2 →
        x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * lam * nu + (n : ℚ) ^ 2) →
        x₁ * x₂ * x₃ = nu ^ 2 →
        ∃ α β : ℚ, (α = 0 ∨ 2 * r ≤ padicValRat p α) ∧ (β = 0 ∨ 3 * r ≤ padicValRat p β) ∧
          w₃ = α * s₃ - β ∧ (s₃ - (s₁ + s₂) = 0 ∨ 5 * r ≤ padicValRat p (s₃ - (s₁ + s₂))) := by
      intro α β lam nu hα_ge hβ_ge hnu0 hα_lam hβ_nu hL1 hL2 hL3 he1 he2 he3
      have hna_neg : -((n : ℚ) ^ 2 * α ^ 2) = 0 ∨
          4 * r ≤ padicValRat p (-((n : ℚ) ^ 2 * α ^ 2)) := by
        have hα2 : α ^ 2 = 0 ∨ 4 * r ≤ padicValRat p (α ^ 2) := by
          rcases hα_ge with rfl | h2r
          · left; simp
          · right; rw [padicValRat.pow]; omega
        rcases padicValRat_ge_of_mul hn2_ge hα2 with h0 | h4
        · left; simp [h0]
        · right; rw [padicValRat.neg]; simpa using h4
      obtain ⟨h1na_ne, h1na_val⟩ := padicValRat_one_add_of_pos (p := p) (by
        rcases hna_neg with h0 | h4
        · left; exact h0
        · right; omega)
      have h1na_ne' : 1 - (n : ℚ) ^ 2 * α ^ 2 ≠ 0 := by simpa [sub_eq_add_neg] using h1na_ne
      have h1na_val' : padicValRat p (1 - (n : ℚ) ^ 2 * α ^ 2) = 0 := by
        simpa [sub_eq_add_neg] using h1na_val
      have hw3_eq' : w₃ = α * s₃ - β := by
        dsimp only [w₃, s₃]
        rw [hα_lam, hβ_nu]
        field_simp [hy₃0, hnu0]
        linear_combination -hL3
      have hs_diff := vieta_s_identity_of_collinear hy₁0 hy₂0 hy₃0 hnu0 hL1 hL2 hL3 he1 he2 he3
        (by rwa [← hα_lam])
      rw [← hα_lam, ← hβ_nu] at hs_diff
      refine ⟨α, β, hα_ge, hβ_ge, hw3_eq', ?_⟩
      by_cases hd0 : s₃ - (s₁ + s₂) = 0
      · left; exact hd0
      · right
        have h2n2αβ : 2 * (n : ℚ) ^ 2 * α * β = 0 ∨
            5 * r ≤ padicValRat p (2 * (n : ℚ) ^ 2 * α * β) := by
          have hαβ := padicValRat_ge_of_mul hα_ge hβ_ge
          have h2n2 := padicValRat_ge_of_zmul (c := 2) hn2_ge
          rcases padicValRat_ge_of_mul h2n2 hαβ with h0 | h5
          · left; simpa [mul_assoc] using h0
          · right
            push_cast at h5
            rw [show (2 : ℚ) * (n : ℚ) ^ 2 * (α * β) = 2 * (n : ℚ) ^ 2 * α * β by ring] at h5
            linarith
        have hnum_ne : 2 * (n : ℚ) ^ 2 * α * β ≠ 0 := by
          intro h0
          apply hd0
          rw [hs_diff, h0, zero_div, neg_zero]
        have h5 := h2n2αβ.resolve_left hnum_ne
        rw [hs_diff, padicValRat.neg, padicValRat.div hnum_ne h1na_ne', h1na_val', sub_zero]
        exact h5
    by_cases hX : x₁ = x₂
    · subst hX
      have hy_eq : y₁ = y₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc₁.trans hc₂.symm) with rfl | hneg
        · rfl
        · exfalso; apply hne0
          apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hneg]
      subst hy_eq
      have hy_neg : y₁ ≠ (En (n : ℚ)).toAffine.negY x₁ y₁ := by
        simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
        intro h0; apply hy₁0; linarith
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
          WeierstrassCurve.Affine.Point.some.injEq] at hsum
      let lam := (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (2 * y₁)
      let nu := y₁ - lam * x₁
      have hx₃_eq : x₃ = lam ^ 2 - 2 * x₁ := by
        rw [← hsum.1]
        have hy' : y₁ ≠ -y₁ := fun h0 => by apply hy₁0; linarith
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hy', lam]
        field_simp [hy₁0]; ring
      have hy₃_eq : y₃ = lam * (x₁ - x₃) - y₁ := by
        rw [← hsum.2, ← hsum.1]
        have hy' : y₁ ≠ -y₁ := fun h0 => by apply hy₁0; linarith
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
          WeierstrassCurve.Affine.negY, hy', lam]
        field_simp [hy₁0]; ring
      have hden_term : 2 * (n : ℚ) ^ 2 * s₁ * w₁ = 0 ∨
          4 * r ≤ padicValRat p (2 * (n : ℚ) ^ 2 * s₁ * w₁) := by
        have hsw := padicValRat_ge_of_mul (Or.inr hs₁_ge) (Or.inr hw₁_ge)
        have h2n2 := padicValRat_ge_of_zmul (c := 2) hn2_ge
        rcases padicValRat_ge_of_mul h2n2 hsw with h0 | h4
        · left; simpa [mul_assoc] using h0
        · right
          push_cast at h4
          rw [← mul_assoc] at h4
          linarith
      obtain ⟨hd1_ne, hd1_val⟩ := padicValRat_one_add_of_pos (p := p) (by
        rcases hden_term with h0 | h4
        · left; exact h0
        · right; omega)
      let α := (3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) / (1 + 2 * (n : ℚ) ^ 2 * s₁ * w₁)
      let β := w₁ - α * s₁
      have hnum_α : 3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2 = 0 ∨
          2 * r ≤ padicValRat p (3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) := by
        have hs12 : s₁ ^ 2 = 0 ∨ 2 * r ≤ padicValRat p (s₁ ^ 2) := by
          right; rw [padicValRat.pow]; omega
        have hw12 : w₁ ^ 2 = 0 ∨ 6 * r ≤ padicValRat p (w₁ ^ 2) := by
          right; rw [padicValRat.pow]; omega
        have hB := padicValRat_ge_of_mul hn2_ge hw12
        refine padicValRat_ge_of_sub (padicValRat_ge_of_zmul (c := 3) hs12) ?_
        rcases hB with h0 | h6
        · left; exact h0
        · right; omega
      have hα_ge : α = 0 ∨ 2 * r ≤ padicValRat p α := by
        dsimp only [α]
        by_cases hnum0 : 3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2 = 0
        · left; simp [hnum0]
        · right
          rw [padicValRat.div hnum0 hd1_ne, hd1_val, sub_zero]
          exact hnum_α.resolve_left hnum0
      have hβ_ge : β = 0 ∨ 3 * r ≤ padicValRat p β := by
        dsimp only [β]
        refine padicValRat_ge_of_sub (Or.inr hw₁_ge) ?_
        rcases padicValRat_ge_of_mul hα_ge (Or.inr hs₁_ge) with h0 | h3
        · left; exact h0
        · right; linarith
      have hnu0 : nu ≠ 0 := by
        intro hnu
        have hEq : 2 * y₁ ^ 2 - (3 * x₁ ^ 2 - (n : ℚ) ^ 2) * x₁ = 0 := by
          dsimp only [nu, lam] at hnu
          field_simp [hy₁0] at hnu
          linarith
        have hx1_sq : x₁ ^ 2 = -(n : ℚ) ^ 2 := by
          have : x₁ * (x₁ ^ 2 + (n : ℚ) ^ 2) = 0 := by linear_combination 2 * hc₁ - hEq
          rcases mul_eq_zero.mp this with rfl | hsum0
          · exact absurd rfl hx₁0
          · linarith
        have hvn := padicValRat_int_nonneg (p := p) n
        have hv2 := congrArg (padicValRat p) hx1_sq
        rw [padicValRat.pow, padicValRat.neg, padicValRat.pow] at hv2
        omega
      have hα_lam : α = -lam / nu := by
        have hy12_ne0 : y₁ ^ 2 ≠ 0 := pow_ne_zero 2 hy₁0
        have hden_eq_Q : (1 + 2 * (n : ℚ) ^ 2 * s₁ * w₁) * y₁ ^ 2 = y₁ ^ 2 + 2 * (n : ℚ) ^ 2 * x₁ := by
          dsimp only [s₁, w₁]; field_simp [hy₁0]
        have hnum_eq_Q : (3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) * y₁ ^ 2 = 3 * x₁ ^ 2 - (n : ℚ) ^ 2 := by
          dsimp only [s₁, w₁]; field_simp [hy₁0]
        have hnu_eq_Q : nu * (2 * y₁) = 2 * y₁ ^ 2 - (3 * x₁ ^ 2 - (n : ℚ) ^ 2) * x₁ := by
          dsimp only [nu, lam]; field_simp [hy₁0]
        have h2y1_ne0 : 2 * y₁ ≠ 0 := mul_ne_zero (by norm_num) hy₁0
        have hden_sum : y₁ ^ 2 + 2 * (n : ℚ) ^ 2 * x₁ = -(nu * (2 * y₁)) := by
          rw [hnu_eq_Q]; linear_combination 3 * hc₁
        calc
          α = ((3 * s₁ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) * y₁ ^ 2) /
                ((1 + 2 * (n : ℚ) ^ 2 * s₁ * w₁) * y₁ ^ 2) := by
              dsimp only [α]; exact (mul_div_mul_right _ _ hy12_ne0).symm
          _ = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (-(nu * (2 * y₁))) := by
              rw [hnum_eq_Q, hden_eq_Q, hden_sum]
          _ = (-lam * (2 * y₁)) / (nu * (2 * y₁)) := by
              dsimp only [lam]; field_simp [hy₁0, hnu0]
          _ = -lam / nu := mul_div_mul_right (-lam) nu h2y1_ne0
      have hβ_nu : β = 1 / nu := by
        dsimp only [β, w₁, s₁]
        rw [hα_lam]
        field_simp [hy₁0, hnu0]
        dsimp only [nu]
        ring
      have he1 : x₁ + x₁ + x₃ = lam ^ 2 := by rw [hx₃_eq]; ring
      have he2 : x₁ * x₁ + x₁ * x₃ + x₃ * x₁ = -(2 * lam * nu + (n : ℚ) ^ 2) := by
        dsimp only [nu]
        rw [hx₃_eq]
        have h2lam : 2 * lam * y₁ = 3 * x₁ ^ 2 - (n : ℚ) ^ 2 := by
          dsimp only [lam]; field_simp [hy₁0]
        linear_combination h2lam
      have he3 : x₁ * x₁ * x₃ = nu ^ 2 := by
        dsimp only [nu]
        rw [hx₃_eq]
        dsimp only [lam]
        field_simp [hy₁0]
        have hy4 : y₁ ^ 4 = (x₁ ^ 3 - (n : ℚ) ^ 2 * x₁) ^ 2 := by rw [← hc₁]; ring
        ring_nf
        rw [hy4, hc₁]
        ring
      exact finish_from_alpha_beta α β lam nu hα_ge hβ_ge hnu0 hα_lam hβ_nu
        (by dsimp only [nu]; ring) (by dsimp only [nu]; ring)
        (by dsimp only [nu]; rw [hy₃_eq]; ring) he1 he2 he3
    · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX,
          WeierstrassCurve.Affine.Point.some.injEq] at hsum
      let lam := (y₁ - y₂) / (x₁ - x₂)
      let nu := y₁ - lam * x₁
      have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hX
      have hx₃_eq : x₃ = lam ^ 2 - x₁ - x₂ := by
        rw [← hsum.1]
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hX, lam]
      have hy₃_eq : y₃ = lam * (x₁ - x₃) - y₁ := by
        rw [← hsum.2, ← hsum.1]
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
          WeierstrassCurve.Affine.negY, hX, lam]
        ring
      have hs_ne : s₁ ≠ s₂ := by
        intro hs_eq
        have hw_diff : (w₁ - w₂) * (1 + (n : ℚ) ^ 2 * s₁ * (w₁ + w₂)) = 0 := by
          have hw_sub : w₁ - w₂ =
              (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2) := by
            calc
              w₁ - w₂ = (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - w₂ := congrArg (· - w₂) hw₁_eq
              _ = (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2) :=
                congrArg ((s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - ·) hw₂_eq
          calc
            (w₁ - w₂) * (1 + (n : ℚ) ^ 2 * s₁ * (w₁ + w₂))
                = (w₁ - w₂) + (n : ℚ) ^ 2 * s₁ * (w₁ ^ 2 - w₂ ^ 2) := by ring
            _ = ((s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2)) +
                  (n : ℚ) ^ 2 * s₁ * (w₁ ^ 2 - w₂ ^ 2) := by rw [hw_sub]
            _ = 0 := by rw [hs_eq]; ring
        have h1_pos : 1 + (n : ℚ) ^ 2 * s₁ * (w₁ + w₂) ≠ 0 := by
          have hterm : (n : ℚ) ^ 2 * s₁ * (w₁ + w₂) = 0 ∨
              4 * r ≤ padicValRat p ((n : ℚ) ^ 2 * s₁ * (w₁ + w₂)) := by
            have hw12 := padicValRat_ge_of_add (Or.inr hw₁_ge) (Or.inr hw₂_ge)
            have hn2s := padicValRat_ge_of_mul hn2_ge (Or.inr hs₁_ge)
            rcases padicValRat_ge_of_mul hn2s hw12 with h0 | h4
            · left; simpa [mul_assoc] using h0
            · right; linarith
          exact (padicValRat_one_add_of_pos (p := p) (by
            rcases hterm with h0 | h4
            · left; exact h0
            · right; omega)).1
        have hw_eq : w₁ = w₂ := sub_eq_zero.mp ((mul_eq_zero.mp hw_diff).resolve_right h1_pos)
        have hy_eq : y₁ = y₂ := by
          dsimp only [w₁, w₂] at hw_eq
          field_simp [hy₁0, hy₂0] at hw_eq
          exact hw_eq.symm
        have hx_eq : x₁ = x₂ := by
          dsimp only [s₁, s₂] at hs_eq
          rw [hy_eq] at hs_eq
          field_simp [hy₂0] at hs_eq
          exact hs_eq
        exact hX hx_eq
      have hden_term : (n : ℚ) ^ 2 * s₂ * (w₁ + w₂) = 0 ∨
          4 * r ≤ padicValRat p ((n : ℚ) ^ 2 * s₂ * (w₁ + w₂)) := by
        have hw12 := padicValRat_ge_of_add (Or.inr hw₁_ge) (Or.inr hw₂_ge)
        have hn2s := padicValRat_ge_of_mul hn2_ge (Or.inr hs₂_ge)
        rcases padicValRat_ge_of_mul hn2s hw12 with h0 | h4
        · left; simpa [mul_assoc] using h0
        · right; linarith
      obtain ⟨hd1_ne, hd1_val⟩ := padicValRat_one_add_of_pos (p := p) (by
        rcases hden_term with h0 | h4
        · left; exact h0
        · right; omega)
      let α := (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) /
          (1 + (n : ℚ) ^ 2 * s₂ * (w₁ + w₂))
      let β := w₁ - α * s₁
      have hnum_α : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2 = 0 ∨
          2 * r ≤ padicValRat p (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) := by
        have hs12 : s₁ ^ 2 = 0 ∨ 2 * r ≤ padicValRat p (s₁ ^ 2) := by
          right; rw [padicValRat.pow]; omega
        have hs1s2 : s₁ * s₂ = 0 ∨ 2 * r ≤ padicValRat p (s₁ * s₂) := by
          rcases padicValRat_ge_of_mul (Or.inr hs₁_ge) (Or.inr hs₂_ge) with h0 | h2
          · left; exact h0
          · right; linarith
        have hs22 : s₂ ^ 2 = 0 ∨ 2 * r ≤ padicValRat p (s₂ ^ 2) := by
          right; rw [padicValRat.pow]; omega
        have hw12 : w₁ ^ 2 = 0 ∨ 6 * r ≤ padicValRat p (w₁ ^ 2) := by
          right; rw [padicValRat.pow]; omega
        have hB := padicValRat_ge_of_mul hn2_ge hw12
        refine padicValRat_ge_of_sub
          (padicValRat_ge_of_add (padicValRat_ge_of_add hs12 hs1s2) hs22) ?_
        rcases hB with h0 | h6
        · left; exact h0
        · right; omega
      have hα_ge : α = 0 ∨ 2 * r ≤ padicValRat p α := by
        dsimp only [α]
        by_cases hnum0 : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2 = 0
        · left; simp [hnum0]
        · right
          rw [padicValRat.div hnum0 hd1_ne, hd1_val, sub_zero]
          exact hnum_α.resolve_left hnum0
      have hβ_ge : β = 0 ∨ 3 * r ≤ padicValRat p β := by
        dsimp only [β]
        refine padicValRat_ge_of_sub (Or.inr hw₁_ge) ?_
        rcases padicValRat_ge_of_mul hα_ge (Or.inr hs₁_ge) with h0 | h3
        · left; exact h0
        · right; linarith
      have hnu0 : nu ≠ 0 := by
        intro hnu
        apply hs_ne
        have hcross : x₁ * y₂ = x₂ * y₁ := by
          dsimp only [nu, lam] at hnu
          field_simp [hdiff_ne] at hnu
          linarith
        dsimp only [s₁, s₂]
        field_simp [hy₁0, hy₂0]
        rw [mul_comm y₁ x₂]
        exact hcross
      have hα_w : α = (w₁ - w₂) / (s₁ - s₂) := by
        have hprod : (w₁ - w₂) * (1 + (n : ℚ) ^ 2 * s₂ * (w₁ + w₂)) =
            (s₁ - s₂) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) := by
          have hw1_sub : w₁ - w₂ =
              (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2) := by
            calc
              w₁ - w₂ = (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - w₂ := congrArg (· - w₂) hw₁_eq
              _ = (s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2) :=
                congrArg ((s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - ·) hw₂_eq
          calc
            (w₁ - w₂) * (1 + (n : ℚ) ^ 2 * s₂ * (w₁ + w₂))
                = (w₁ - w₂) + (n : ℚ) ^ 2 * s₂ * (w₁ ^ 2 - w₂ ^ 2) := by ring
            _ = ((s₁ ^ 3 - (n : ℚ) ^ 2 * s₁ * w₁ ^ 2) - (s₂ ^ 3 - (n : ℚ) ^ 2 * s₂ * w₂ ^ 2)) +
                  (n : ℚ) ^ 2 * s₂ * (w₁ ^ 2 - w₂ ^ 2) := by rw [hw1_sub]
            _ = (s₁ - s₂) * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 - (n : ℚ) ^ 2 * w₁ ^ 2) := by ring
        dsimp only [α]
        rw [div_eq_div_iff hd1_ne (sub_ne_zero.mpr hs_ne), mul_comm _ (s₁ - s₂)]
        exact hprod.symm
      have hα_lam : α = -lam / nu := by
        rw [hα_w]
        dsimp only [w₁, w₂, s₁, s₂, lam, nu]
        have hs_diff_ne : x₁ / y₁ - x₂ / y₂ ≠ 0 := sub_ne_zero.mpr hs_ne
        have hxy0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by
          intro h0; apply hs_diff_ne; field_simp [hy₁0, hy₂0]; linarith
        field_simp [hy₁0, hy₂0, hdiff_ne, hnu0, hs_diff_ne, hxy0]
        ring
      have hβ_nu : β = 1 / nu := by
        dsimp only [β, w₁, s₁]
        rw [hα_lam]
        field_simp [hy₁0, hnu0]
        dsimp only [nu]
        ring
      have he1 : x₁ + x₂ + x₃ = lam ^ 2 := by rw [hx₃_eq]; ring
      have he2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * lam * nu + (n : ℚ) ^ 2) := by
        dsimp only [nu]
        rw [hx₃_eq]
        dsimp only [lam]
        field_simp [hdiff_ne]
        linear_combination (x₁ - x₂) * (hc₁ - hc₂)
      have he3 : x₁ * x₂ * x₃ = nu ^ 2 := by
        dsimp only [nu]
        rw [hx₃_eq]
        dsimp only [lam]
        field_simp [hdiff_ne]
        linear_combination x₂ * (x₁ - x₂) * hc₁ - x₁ * (x₁ - x₂) * hc₂
      exact finish_from_alpha_beta α β lam nu hα_ge hβ_ge hnu0 hα_lam hβ_nu
        (by dsimp only [nu]; ring)
        (by dsimp only [nu, lam]; field_simp [hdiff_ne]; ring)
        (by dsimp only [nu]; rw [hy₃_eq]; ring) he1 he2 he3
  obtain ⟨α, β, hα_ge, hβ_ge, hw3_lin, hs_diff⟩ := hvieta
  have hs_diff' : s₃ - (s₁ + s₂) = 0 ∨ r + 4 ≤ padicValRat p (s₃ - (s₁ + s₂)) := by
    rcases hs_diff with h0 | h5
    · left; exact h0
    · right; omega
  have hs₃_ge : r ≤ padicValRat p s₃ := by
    have hsum_ge : s₁ + s₂ = 0 ∨ r ≤ padicValRat p (s₁ + s₂) :=
      padicValRat_ge_of_add (Or.inr hs₁_ge) (Or.inr hs₂_ge)
    have htot := padicValRat_ge_of_add hsum_ge (by
      rcases hs_diff' with h0 | h4
      · left; exact h0
      · right; omega)
    have hs₃_eq : s₃ = (s₁ + s₂) + (s₃ - (s₁ + s₂)) := by ring
    rw [← hs₃_eq] at htot
    exact htot.resolve_left (div_ne_zero hx₃0 hy₃0)
  have hw₃_ge : 3 * r ≤ padicValRat p w₃ := by
    rw [hw3_lin]
    have hαs3 : α * s₃ = 0 ∨ 3 * r ≤ padicValRat p (α * s₃) := by
      rcases padicValRat_ge_of_mul hα_ge (Or.inr hs₃_ge) with h0 | h3
      · left; exact h0
      · right; linarith
    have htot := padicValRat_ge_of_sub hαs3 hβ_ge
    exact htot.resolve_left (by rw [← hw3_lin]; exact div_ne_zero one_ne_zero hy₃0)
  have hw₃_fac : w₃ * (1 + (n : ℚ) ^ 2 * s₃ * w₃) = s₃ ^ 3 := by linear_combination hw₃_eq
  have h1w_term : (n : ℚ) ^ 2 * s₃ * w₃ = 0 ∨ 4 * r ≤ padicValRat p ((n : ℚ) ^ 2 * s₃ * w₃) := by
    have hsw := padicValRat_ge_of_mul (Or.inr hs₃_ge) (Or.inr hw₃_ge)
    rcases padicValRat_ge_of_mul hn2_ge hsw with h0 | h4
    · left; simpa [mul_assoc] using h0
    · right; rw [← mul_assoc] at h4; linarith
  obtain ⟨h1w_ne, h1w_val⟩ := padicValRat_one_add_of_pos (p := p) (by
    rcases h1w_term with h0 | h4
    · left; exact h0
    · right; omega)
  have hv_w3 : padicValRat p w₃ = 3 * padicValRat p s₃ := by
    have hv := congrArg (padicValRat p) hw₃_fac
    rw [padicValRat.mul (div_ne_zero one_ne_zero hy₃0) h1w_ne, h1w_val, add_zero, padicValRat.pow] at hv
    exact hv
  have hv_x3 : padicValRat p x₃ ≤ -(2 * r) := by
    have hx₃_eq : x₃ = s₃ / w₃ := by dsimp only [s₃, w₃]; field_simp [hy₃0]
    have hs₃_ge' : r ≤ padicValRat p (x₃ / y₃) := hs₃_ge
    have hv_w3' : padicValRat p w₃ = 3 * padicValRat p (x₃ / y₃) := hv_w3
    rw [hx₃_eq, padicValRat.div (div_ne_zero hx₃0 hy₃0) (div_ne_zero one_ne_zero hy₃0), hv_w3']
    omega
  refine ⟨x₃, y₃, h₃, hsum, hv_x3, ?_⟩
  rw [hsum, hT₃_eq, hT₁_eq, hT₂_eq]
  exact hs_diff'

/-- **Formal-group `p`-adic integrality of odd-prime torsion on `E_n(ℚ)`**:
if `Q ≠ 0` has odd prime order `q`, then for every prime `p`, `0 ≤ padicValRat p x(Q)`
(hence `x(Q).den = 1` and `y(Q).den = 1`). -/
private theorem padicValRat_nonneg_of_odd_prime_order {n : ℤ} (hn : n ≠ 0) {q : ℕ}
    (hq : q.Prime) (_hq2 : q ≠ 2) (Q : (En (n : ℚ)).toAffine.Point) (hQ0 : Q ≠ 0)
    (hqQ : q • Q = 0) {p : ℕ} (hp : p.Prime) {x y : ℚ}
    {hns : (En (n : ℚ)).toAffine.Nonsingular x y} (hQx : Q = .some x y hns) :
    0 ≤ padicValRat p x := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hx_neg_not
  have hx_neg : padicValRat p x < 0 := lt_of_not_ge hx_neg_not
  have hc0 : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp hns.1
  obtain ⟨r, hr, hx0, hy0, hvx, hvy⟩ := neg_padicValRat_curve hx_neg hc0
  have hTQ_val : padicValRat p (formalT (n : ℚ) Q) = r := by
    rw [hQx]; simp only [formalT, hy0, ↓reduceIte, padicValRat.div hx0 hy0, hvx, hvy]; omega
  have hTQ_ne0 : formalT (n : ℚ) Q ≠ 0 := by
    rw [hQx]; simp only [formalT, hy0, ↓reduceIte]; exact div_ne_zero hx0 hy0
  have hmul_ne0 : ∀ m : ℕ, 1 ≤ m → m < q → m • Q ≠ 0 := by
    intro m hm1 hmq hm0
    have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 hmq)).symm
    have h1 : (Nat.gcd m q) • Q = 0 := by
      have hm_z : (m : ℤ) • Q = 0 := by rwa [natCast_zsmul]
      have hq_z : (q : ℤ) • Q = 0 := by rwa [natCast_zsmul]
      have : (Nat.gcd m q : ℤ) • Q = 0 := by
        calc
          (Nat.gcd m q : ℤ) • Q = ((m : ℤ) * m.gcdA q + (q : ℤ) * m.gcdB q) • Q := by
            rw [Nat.gcd_eq_gcd_ab m q]
          _ = m.gcdA q • ((m : ℤ) • Q) + m.gcdB q • ((q : ℤ) • Q) := by
            rw [add_zsmul, mul_comm (m : ℤ) (m.gcdA q), mul_comm (q : ℤ) (m.gcdB q), mul_zsmul, mul_zsmul]
          _ = 0 := by rw [hm_z, hq_z, zsmul_zero, zsmul_zero, add_zero]
      rwa [natCast_zsmul] at this
    rw [hcop.gcd_eq_one, one_nsmul] at h1
    exact hQ0 h1
  have hind : ∀ m : ℕ, 1 ≤ m → m < q →
      ∃ (xm ym : ℚ) (hm : (En (n : ℚ)).toAffine.Nonsingular xm ym),
        m • Q = .some xm ym hm ∧ padicValRat p xm ≤ -(2 * r) ∧
        (formalT (n : ℚ) (m • Q) - (m : ℚ) * formalT (n : ℚ) Q = 0 ∨
          r + 4 ≤ padicValRat p (formalT (n : ℚ) (m • Q) - (m : ℚ) * formalT (n : ℚ) Q)) := by
    intro m hm1 hmq
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨x, y, hns, by simpa using hQx, by omega, Or.inl (by simp)⟩
      · have hm1' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        obtain ⟨xm, ym, hm_ns, hm_eq, hxm_neg, hm_diff⟩ := ih hm1' (by omega)
        have hstep := formalGroup_add_step hn hr hm_eq hQx hxm_neg (by omega)
          (by rw [← succ_nsmul]; exact hmul_ne0 (m + 1) (by omega) hmq)
        obtain ⟨x', y', h', hsum_eq, hx'_neg, hstep_diff⟩ := hstep
        refine ⟨x', y', h', by rwa [succ_nsmul], hx'_neg, ?_⟩
        rw [succ_nsmul]
        have hdecomp : formalT (n : ℚ) (m • Q + Q) - ((m + 1 : ℕ) : ℚ) * formalT (n : ℚ) Q =
            (formalT (n : ℚ) (m • Q + Q) - (formalT (n : ℚ) (m • Q) + formalT (n : ℚ) Q)) +
            (formalT (n : ℚ) (m • Q) - (m : ℚ) * formalT (n : ℚ) Q) := by
          push_cast; ring
        rw [hdecomp]
        exact padicValRat_ge_of_add hstep_diff hm_diff
  have hqm1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  obtain ⟨_, _, _, hqm1_eq, _, hqm1_diff⟩ := hind (q - 1) hqm1 (by omega)
  have hqm1_negQ : (q - 1) • Q = -Q := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel hq.pos, hqQ]
  have hTq : formalT (n : ℚ) ((q - 1) • Q) - ((q - 1 : ℕ) : ℚ) * formalT (n : ℚ) Q =
      -((q : ℚ) * formalT (n : ℚ) Q) := by
    rw [hqm1_negQ, formalT_neg]
    have : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      have := hq.pos
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [this]; ring
  rw [hTq] at hqm1_diff
  have hqT_ne : -((q : ℚ) * formalT (n : ℚ) Q) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) hTQ_ne0)
  have hval_le : r + 4 ≤ padicValRat p (-((q : ℚ) * formalT (n : ℚ) Q)) :=
    hqm1_diff.resolve_left hqT_ne
  rw [padicValRat.neg, padicValRat.mul (Nat.cast_ne_zero.mpr hq.ne_zero) hTQ_ne0, hTQ_val] at hval_le
  have hvpq : padicValRat p (q : ℚ) ≤ 1 := by
    by_cases hpq : p = q
    · subst hpq
      rw [padicValRat_prime_self hp]
    · have hpndvd : ¬ (p : ℤ) ∣ (q : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        intro hd
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      rw [← Int.cast_natCast q, padicValRat_int_zero_of_not_dvd hpndvd]
      norm_num
  omega

private lemma padicValRat_int_pos_of_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha0 : a ≠ 0) (hdvd : (p : ℤ) ∣ a) :
    0 < padicValRat p (a : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hk0 : k ≠ 0 := right_ne_zero_of_mul ha0
  rw [Int.cast_mul, padicValRat.mul (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Int.cast_ne_zero.mpr hk0), Int.cast_natCast, padicValRat_prime_self hp]
  linarith [padicValRat_int_nonneg (p := p) k]

lemma isInt_of_odd_prime_order {n : ℤ} (hn : n ≠ 0) {q : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) {R : (En (n : ℚ)).toAffine.Point}
    (hR0 : R ≠ 0) (hqR : q • R = 0) {x y : ℚ}
    {hns : (En (n : ℚ)).toAffine.Nonsingular x y} (hRx : R = .some x y hns) :
    x.den = 1 ∧ y.den = 1 := by
  have hx_den : x.den = 1 := by
    by_contra hne
    let p := x.den.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne
    have hp_den : p ∣ x.den := Nat.minFac_dvd x.den
    have : Fact p.Prime := ⟨hp_prime⟩
    have hnonneg := padicValRat_nonneg_of_odd_prime_order hn hq hq2 R hR0 hqR hp_prime hRx
    have hx_ne0 : x ≠ 0 := fun hx0 => by subst hx0; exact hne rfl
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have hp_ndvd_num : ¬ (p : ℤ) ∣ x.num := by
      rw [Int.natCast_dvd]
      exact fun hdn => hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hdn hp_den)
    have hx_num0 : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx_ne0)
    have hx_den0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hv_num : padicValRat p (x.num : ℚ) = 0 := padicValRat_int_zero_of_not_dvd hp_ndvd_num
    have hv_den : 0 < padicValRat p (x.den : ℚ) := by
      rw [← Int.cast_natCast x.den]
      exact padicValRat_int_pos_of_dvd hp_prime (by exact_mod_cast x.den_nz)
        (Int.natCast_dvd_natCast.mpr hp_den)
    have hx_neg' : padicValRat p x < 0 := by
      rw [← Rat.num_div_den x, padicValRat.div hx_num0 hx_den0, hv_num, zero_sub]
      omega
    omega
  have hy_den : y.den = 1 := by
    have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp hns.1
    have hx_int : x = (x.num : ℚ) := by rw [← Rat.num_div_den x, hx_den]; simp
    rw [hx_int] at hcurve
    have hy_sq : y ^ 2 = ((x.num ^ 3 - n ^ 2 * x.num : ℤ) : ℚ) := by push_cast; exact hcurve
    by_contra hne
    let p := y.den.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne
    have hp_den : p ∣ y.den := Nat.minFac_dvd y.den
    have hZ : y.num ^ 2 = (x.num ^ 3 - n ^ 2 * x.num) * (y.den : ℤ) ^ 2 := by
      have h1 : ((y.num : ℚ) / y.den) ^ 2 = ((x.num ^ 3 - n ^ 2 * x.num : ℤ) : ℚ) := by
        simpa [Rat.num_div_den] using hy_sq
      have hd0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      field_simp [hd0] at h1
      have hZ_Q : ((y.num : ℚ)) ^ 2 = (((x.num ^ 3 - n ^ 2 * x.num) * (y.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast at h1 ⊢
        linear_combination h1
      exact_mod_cast hZ_Q
    have hp_num2 : (p : ℤ) ∣ y.num ^ 2 := by
      rw [hZ]
      exact dvd_trans (dvd_pow_self _ two_ne_zero)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_den) 2) _)
    have hp_num : p ∣ y.num.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact Int.Prime.dvd_pow' hp_prime hp_num2
    exact hp_prime.not_dvd_one (y.reduced ▸ Nat.dvd_gcd hp_num hp_den)
  exact ⟨hx_den, hy_den⟩

def EnZMod {p : ℕ} (n : ZMod p) : WeierstrassCurve (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -n ^ 2
  a₆ := 0

lemma EnZMod_equation_iff {p : ℕ} (n x y : ZMod p) :
    (EnZMod n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [EnZMod, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linear_combination h

lemma EnZMod_nonsingular_of_eq {p : ℕ} [Fact p.Prime] {n x y : ZMod p}
    (h2P : (2 : ZMod p) ≠ 0) (hn : n ≠ 0) (heq : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    (EnZMod n).toAffine.Nonsingular x y := by
  have hΔ : (EnZMod n).toAffine.Δ ≠ 0 := by
    have hΔeq : (EnZMod n).toAffine.Δ = ((2 : ZMod p) * n) ^ 6 := by
      simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔeq]
    exact pow_ne_zero 6 (mul_ne_zero h2P hn)
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((EnZMod_equation_iff n x y).mpr heq)

noncomputable def redMod {n : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp2n : ¬ (p : ℤ) ∣ 2 * n) :
    (En (n : ℚ)).toAffine.Point → (EnZMod (n : ZMod p)).toAffine.Point
  | .zero => 0
  | .some x y hns =>
      if hx : x.den = 1 then
        if hy : y.den = 1 then
          .some (x.num : ZMod p) (y.num : ZMod p) (by
            have hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := (En_equation_iff (n : ℚ) x y).mp hns.1
            have hx_eq : x = (x.num : ℚ) := by rw [← Rat.num_div_den x, hx]; simp
            have hy_eq : y = (y.num : ℚ) := by rw [← Rat.num_div_den y, hy]; simp
            rw [hx_eq, hy_eq] at hcurve
            have hcZ : y.num ^ 2 = x.num ^ 3 - n ^ 2 * x.num := by exact_mod_cast hcurve
            have hcP : (y.num : ZMod p) ^ 2 =
                (x.num : ZMod p) ^ 3 - (n : ZMod p) ^ 2 * (x.num : ZMod p) := by
              have := congrArg (Int.cast : ℤ → ZMod p) hcZ
              push_cast at this
              exact this
            have hp_prime : p.Prime := Fact.out
            have h2P : (2 : ZMod p) ≠ 0 := by
              intro h0
              have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)
            have hnP : (n : ZMod p) ≠ 0 := by
              intro h0
              apply hp2n
              exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0) 2
            exact EnZMod_nonsingular_of_eq h2P hnP hcP)
        else 0
      else 0

lemma redMod_add_of_integral {n : ℤ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp2n : ¬ (p : ℤ) ∣ 2 * n)
    {P₁ P₂ : (En (n : ℚ)).toAffine.Point}
    (h1 : P₁ = 0 ∨ ∃ x y h, P₁ = .some x y h ∧ x.den = 1 ∧ y.den = 1)
    (h2 : P₂ = 0 ∨ ∃ x y h, P₂ = .some x y h ∧ x.den = 1 ∧ y.den = 1)
    (h12 : P₁ + P₂ = 0 ∨ ∃ x y h, P₁ + P₂ = .some x y h ∧ x.den = 1 ∧ y.den = 1)
    (hsub : P₁ - P₂ = 0 ∨ ∃ x y h, P₁ - P₂ = .some x y h ∧ x.den = 1 ∧ y.den = 1)
    (hdbl : P₁ + P₁ = 0 ∨ ∃ x y h, P₁ + P₁ = .some x y h ∧ x.den = 1 ∧ y.den = 1)
    (hdbl₂ : P₂ + P₂ = 0 ∨ ∃ x y h, P₂ + P₂ = .some x y h ∧ x.den = 1 ∧ y.den = 1) :
    redMod hp2 hp2n (P₁ + P₂) = redMod hp2 hp2n P₁ + redMod hp2 hp2n P₂ := by
  rcases h1 with rfl | ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩
  · simp [redMod]
  rcases h2 with rfl | ⟨x₂, y₂, h₂, rfl, hx₂, hy₂⟩
  · simp [redMod]
  have hp_prime : p.Prime := Fact.out
  have hnP : (n : ZMod p) ≠ 0 := by
    intro h0; exact hp2n (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0) 2)
  have h2P : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)
  have hx1_eq : x₁ = (x₁.num : ℚ) := by rw [← Rat.num_div_den x₁, hx₁]; simp
  have hy1_eq : y₁ = (y₁.num : ℚ) := by rw [← Rat.num_div_den y₁, hy₁]; simp
  have hx2_eq : x₂ = (x₂.num : ℚ) := by rw [← Rat.num_div_den x₂, hx₂]; simp
  have hy2_eq : y₂ = (y₂.num : ℚ) := by rw [← Rat.num_div_den y₂, hy₂]; simp
  have hc₁ : y₁.num ^ 2 = x₁.num ^ 3 - n ^ 2 * x₁.num := by
    have := (En_equation_iff (n : ℚ) x₁ y₁).mp h₁.1
    rw [hx1_eq, hy1_eq] at this; exact_mod_cast this
  have hc₂ : y₂.num ^ 2 = x₂.num ^ 3 - n ^ 2 * x₂.num := by
    have := (En_equation_iff (n : ℚ) x₂ y₂).mp h₂.1
    rw [hx2_eq, hy2_eq] at this; exact_mod_cast this
  have hnQ : (n : ℚ) ≠ 0 := fun h0 => by
    have : n = 0 := Int.cast_eq_zero.mp h0
    subst this; exact hp2n (dvd_zero _)
  -- Helper: if x and y are ints on E_n and p | y, then P + P ≠ 0 forces non-integral 2P!
  have two_tors_mod : ∀ (a b : ℤ) (hab : (En (n : ℚ)).toAffine.Nonsingular (a : ℚ) (b : ℚ)),
      ((a : ℚ) : ℚ).den = 1 → ((b : ℚ) : ℚ).den = 1 →
      ((.some (a : ℚ) (b : ℚ) hab : (En (n : ℚ)).toAffine.Point) + .some (a : ℚ) (b : ℚ) hab = 0 ∨
        ∃ x y h, (.some (a : ℚ) (b : ℚ) hab + .some (a : ℚ) (b : ℚ) hab : (En (n : ℚ)).toAffine.Point) =
          .some x y h ∧ x.den = 1 ∧ y.den = 1) →
      (b : ZMod p) = 0 → b = 0 := by
    intro a b hab _ _ hdbl_ab hbP
    by_contra hb0
    have hba : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hy_neg : (b : ℚ) ≠ (En (n : ℚ)).toAffine.negY (a : ℚ) (b : ℚ) := by
      simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      intro h0; apply hba; linarith
    have hdbl_eq : (Affine.Point.some (a : ℚ) (b : ℚ) hab + .some (a : ℚ) (b : ℚ) hab :
        (En (n : ℚ)).toAffine.Point) = .some _ _ _ :=
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg
    rcases hdbl_ab with h0 | ⟨xd, yd, hd, hdeq, hxd, _⟩
    · rw [hdbl_eq] at h0; cases h0
    · rw [hdbl_eq, WeierstrassCurve.Affine.Point.some.injEq] at hdeq
      have hxd_val : 0 ≤ padicValRat p xd := by
        have hx_int : xd = (xd.num : ℚ) := by rw [← Rat.num_div_den xd, hxd]; simp
        rw [hx_int]; exact padicValRat_int_nonneg (p := p) xd.num
      have haddX_val : padicValRat p ((En (n : ℚ)).toAffine.addX (a : ℚ) (a : ℚ)
          ((En (n : ℚ)).toAffine.slope (a : ℚ) (a : ℚ) (b : ℚ) (b : ℚ))) < 0 := by
        have hy' : (b : ℚ) ≠ -(b : ℚ) := fun h0 => by apply hba; linarith
        have haddX_eq : (En (n : ℚ)).toAffine.addX (a : ℚ) (a : ℚ)
            ((En (n : ℚ)).toAffine.slope (a : ℚ) (a : ℚ) (b : ℚ) (b : ℚ)) =
            (((3 * a ^ 2 - n ^ 2 : ℤ) : ℚ) ^ 2 - 8 * (a : ℚ) * (b : ℚ) ^ 2) / ((2 * b : ℤ) : ℚ) ^ 2 := by
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hy']
          field_simp [hba]; push_cast; ring
        have hc_ab : b ^ 2 = a ^ 3 - n ^ 2 * a := by
          have := (En_equation_iff (n : ℚ) (a : ℚ) (b : ℚ)).mp hab.1
          exact_mod_cast this
        have haP : (a : ZMod p) ^ 3 - (n : ZMod p) ^ 2 * (a : ZMod p) = 0 := by
          have := congrArg (Int.cast : ℤ → ZMod p) hc_ab
          push_cast at this
          rw [hbP] at this
          simpa using this.symm
        have hnumP : ((3 * a ^ 2 - n ^ 2 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          push_cast at h0
          have hfac : (a : ZMod p) * ((a : ZMod p) - (n : ZMod p)) * ((a : ZMod p) + (n : ZMod p)) = 0 := by
            linear_combination haP
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rcases mul_eq_zero.mp h1 with ha0 | han
            · rw [ha0] at h0; apply hnP
              have : (n : ZMod p) ^ 2 = 0 := by linear_combination -h0
              exact sq_eq_zero_iff.mp this
            · have ha_n : (a : ZMod p) = (n : ZMod p) := sub_eq_zero.mp han
              rw [ha_n] at h0
              apply h2P
              have h2n2 : (2 : ZMod p) * (n : ZMod p) ^ 2 = 0 := by linear_combination h0
              exact (mul_eq_zero.mp h2n2).resolve_right (pow_ne_zero 2 hnP)
          · have ha_mn : (a : ZMod p) = -(n : ZMod p) := eq_neg_of_add_eq_zero_left h2
            rw [ha_mn] at h0
            apply h2P
            have h2n2 : (2 : ZMod p) * (n : ZMod p) ^ 2 = 0 := by linear_combination h0
            exact (mul_eq_zero.mp h2n2).resolve_right (pow_ne_zero 2 hnP)
        have hnumZ : ((3 * a ^ 2 - n ^ 2 : ℤ) ^ 2 - 8 * a * b ^ 2 : ZMod p) ≠ 0 := by
          push_cast
          rw [hbP]
          simpa using pow_ne_zero 2 hnumP
        have hnum_ne0 : (((3 * a ^ 2 - n ^ 2 : ℤ) ^ 2 - 8 * a * b ^ 2 : ℤ) : ℚ) ≠ 0 := by
          intro h0
          apply hnumZ
          have h0Z : (3 * a ^ 2 - n ^ 2) ^ 2 - 8 * a * b ^ 2 = 0 := Int.cast_eq_zero.mp h0
          have h0P := congrArg (Int.cast : ℤ → ZMod p) h0Z
          push_cast at h0P
          push_cast
          exact h0P
        have hnum_val : padicValRat p (((3 * a ^ 2 - n ^ 2 : ℤ) ^ 2 - 8 * a * b ^ 2 : ℤ) : ℚ) = 0 := by
          rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd, Nat.cast_zero]
          intro hdvd
          exact hnumZ (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd)
        have hden_pos : 0 < padicValRat p (((2 * b : ℤ) : ℚ) ^ 2) := by
          have hdvd : (p : ℤ) ∣ 2 * b :=
            dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbP) 2
          have hpos := padicValRat_int_pos_of_dvd hp_prime (by omega : 2 * b ≠ 0) hdvd
          rw [padicValRat.pow]
          push_cast at hpos ⊢
          linarith
        rw [haddX_eq]
        have hnum_eq' : (((3 * a ^ 2 - n ^ 2 : ℤ) : ℚ) ^ 2 - 8 * (a : ℚ) * (b : ℚ) ^ 2) =
            (((3 * a ^ 2 - n ^ 2 : ℤ) ^ 2 - 8 * a * b ^ 2 : ℤ) : ℚ) := by push_cast; ring
        rw [hnum_eq', padicValRat.div hnum_ne0 (pow_ne_zero 2 (Int.cast_ne_zero.mpr (by omega))),
            hnum_val]
        omega
      rw [hdeq.1] at haddX_val
      omega
  -- Now compare x₁ mod p and x₂ mod p
  by_cases hX : x₁ = x₂
  · subst hX
    by_cases hY : y₁ = (En (n : ℚ)).toAffine.negY x₁ y₂
    · have hY_neg : y₁ = -y₂ := by
        simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hY
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hY]
      have hy_num : y₁.num = -y₂.num := by rw [hy1_eq, hy2_eq] at hY_neg; exact_mod_cast hY_neg
      have hYP : (y₁.num : ZMod p) = (EnZMod (n : ZMod p)).toAffine.negY (x₁.num : ZMod p) (y₂.num : ZMod p) := by
        simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy_num]
      simp only [redMod, hx₁, hy₁, hy₂, ↓reduceDIte]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hYP]
    · have hY_eq : y₁ = y₂ := by
        have e1 := (En_equation_iff (n : ℚ) x₁ y₁).mp h₁.1
        have e2 := (En_equation_iff (n : ℚ) x₁ y₂).mp h₂.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
        · rfl
        · exact absurd (by simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg) hY
      subst hY_eq
      by_cases hy0 : y₁ = 0
      · subst hy0
        have hy_negQ : (0 : ℚ) = (En (n : ℚ)).toAffine.negY x₁ 0 := by
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
        have hy_negP : ((0 : ℚ).num : ZMod p) =
            (EnZMod (n : ZMod p)).toAffine.negY (x₁.num : ZMod p) ((0 : ℚ).num : ZMod p) := by
          simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_negQ]
        simp only [redMod, hx₁, hy₁, ↓reduceDIte]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_negP]
      · have hyP0 : (y₁.num : ZMod p) ≠ 0 := by
          intro h0
          apply hy0
          rw [hy1_eq]
          have hb0 : y₁.num = 0 := two_tors_mod x₁.num y₁.num
            (by simpa [← hx1_eq, ← hy1_eq] using h₁)
            (by simp) (by simp)
            (by simpa [← hx1_eq, ← hy1_eq] using hdbl) h0
          simp [hb0]
        have hy_negQ : y₁ ≠ (En (n : ℚ)).toAffine.negY x₁ y₁ := by
          simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
          intro h0; apply hy0; linarith
        have hy_negP : (y₁.num : ZMod p) ≠
            (EnZMod (n : ZMod p)).toAffine.negY (x₁.num : ZMod p) (y₁.num : ZMod p) := by
          simp only [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
          intro h0
          apply hyP0
          have : (2 : ZMod p) * (y₁.num : ZMod p) = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left h2P
        have hadd_eq : (Affine.Point.some x₁ y₁ h₁ + .some x₁ y₁ h₁ :
            (En (n : ℚ)).toAffine.Point) = .some _ _ _ :=
          WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_negQ
        rcases hdbl with h0 | ⟨xd, yd, hd, hdeq, hxd, hyd⟩
        · rw [hadd_eq] at h0; cases h0
        · rw [hdeq]
          rw [hadd_eq, WeierstrassCurve.Affine.Point.some.injEq] at hdeq
          simp only [redMod, hx₁, hy₁, hxd, hyd, ↓reduceDIte]
          rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_negP,
              WeierstrassCurve.Affine.Point.some.injEq]
          have hxd_eq : xd = (xd.num : ℚ) := by rw [← Rat.num_div_den xd, hxd]; simp
          have hyd_eq : yd = (yd.num : ℚ) := by rw [← Rat.num_div_den yd, hyd]; simp
          have hy' : y₁ ≠ -y₁ := fun h0 => by apply hy0; linarith
          have hyQ0 : (y₁.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by
            intro h0; apply hy0; rw [hy1_eq, h0]; simp)
          have hyP' : (y₁.num : ZMod p) ≠ -(y₁.num : ZMod p) := fun h0 => by
            apply hyP0
            have : (2 : ZMod p) * (y₁.num : ZMod p) = 0 := by linear_combination h0
            exact (mul_eq_zero.mp this).resolve_left h2P
          have hdxQ : (En (n : ℚ)).toAffine.addX x₁ x₁ ((En (n : ℚ)).toAffine.slope x₁ x₁ y₁ y₁) =
              ((3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (2 * y₁)) ^ 2 - 2 * x₁ := by
            simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hy']
            ring
          have hx_idQ : ((xd.num : ℚ)) * ((2 * y₁.num : ℤ) : ℚ) ^ 2 =
              ((3 * x₁.num ^ 2 - n ^ 2 : ℤ) : ℚ) ^ 2 - 2 * (x₁.num : ℚ) * ((2 * y₁.num : ℤ) : ℚ) ^ 2 := by
            have hcalc_Q : xd * (2 * y₁) ^ 2 = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2 := by
              rw [← hdeq.1, hdxQ]
              field_simp [hy0]
            push_cast
            rw [← hxd_eq, ← hx1_eq, ← hy1_eq]
            exact hcalc_Q
          have hx_idZ : xd.num * (2 * y₁.num) ^ 2 =
              (3 * x₁.num ^ 2 - n ^ 2) ^ 2 - 2 * x₁.num * (2 * y₁.num) ^ 2 := by exact_mod_cast hx_idQ
          have hdxP : (EnZMod (n : ZMod p)).toAffine.addX (x₁.num : ZMod p) (x₁.num : ZMod p)
              ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₁.num : ZMod p)
                (y₁.num : ZMod p) (y₁.num : ZMod p)) =
              ((3 * (x₁.num : ZMod p) ^ 2 - (n : ZMod p) ^ 2) / (2 * (y₁.num : ZMod p))) ^ 2 -
                2 * (x₁.num : ZMod p) := by
            simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hyP']
            ring
          have hx_idP : (xd.num : ZMod p) =
              ((EnZMod (n : ZMod p)).toAffine.addX (x₁.num : ZMod p) (x₁.num : ZMod p)
                ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₁.num : ZMod p)
                  (y₁.num : ZMod p) (y₁.num : ZMod p))) := by
            have h1 := congrArg (Int.cast : ℤ → ZMod p) hx_idZ
            push_cast at h1
            rw [hdxP]
            field_simp [h2P, hyP0]
            linear_combination h1
          have hdyQ : (En (n : ℚ)).toAffine.addY x₁ x₁ y₁
              ((En (n : ℚ)).toAffine.slope x₁ x₁ y₁ y₁) =
              ((3 * x₁ ^ 2 - (n : ℚ) ^ 2) / (2 * y₁)) *
                (x₁ - (En (n : ℚ)).toAffine.addX x₁ x₁ ((En (n : ℚ)).toAffine.slope x₁ x₁ y₁ y₁)) - y₁ := by
            simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
              WeierstrassCurve.Affine.negY, hy']
            ring
          have hy_idQ : ((yd.num : ℚ)) * ((2 * y₁.num : ℤ) : ℚ) =
              ((3 * x₁.num ^ 2 - n ^ 2 : ℤ) : ℚ) * ((x₁.num : ℚ) - (xd.num : ℚ)) -
                (y₁.num : ℚ) * ((2 * y₁.num : ℤ) : ℚ) := by
            have hcalc_Q : yd * (2 * y₁) = (3 * x₁ ^ 2 - (n : ℚ) ^ 2) * (x₁ - xd) - y₁ * (2 * y₁) := by
              rw [← hdeq.2, hdyQ, hdeq.1]
              field_simp [hy0]
            push_cast
            rw [← hyd_eq, ← hxd_eq, ← hx1_eq, ← hy1_eq]
            exact hcalc_Q
          have hy_idZ : yd.num * (2 * y₁.num) =
              (3 * x₁.num ^ 2 - n ^ 2) * (x₁.num - xd.num) - y₁.num * (2 * y₁.num) := by
            exact_mod_cast hy_idQ
          have hdyP : (EnZMod (n : ZMod p)).toAffine.addY (x₁.num : ZMod p) (x₁.num : ZMod p)
              (y₁.num : ZMod p) ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₁.num : ZMod p)
                (y₁.num : ZMod p) (y₁.num : ZMod p)) =
              ((3 * (x₁.num : ZMod p) ^ 2 - (n : ZMod p) ^ 2) / (2 * (y₁.num : ZMod p))) *
                ((x₁.num : ZMod p) - (EnZMod (n : ZMod p)).toAffine.addX (x₁.num : ZMod p) (x₁.num : ZMod p)
                  ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₁.num : ZMod p)
                    (y₁.num : ZMod p) (y₁.num : ZMod p))) - (y₁.num : ZMod p) := by
            simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
              WeierstrassCurve.Affine.negY, hyP']
            ring
          refine ⟨hx_idP, ?_⟩
          have h1 := congrArg (Int.cast : ℤ → ZMod p) hy_idZ
          push_cast at h1
          rw [hdyP, ← hx_idP]
          field_simp [h2P, hyP0]
          linear_combination h1
  · by_cases hxP : (x₁.num : ZMod p) = (x₂.num : ZMod p)
    · exfalso
      -- Impossible! Either y₁ ≡ -y₂ mod p (contradicting h12 integral) or y₁ ≡ y₂ mod p (contradicting hsub integral)!
      have hy_sqP : (y₁.num : ZMod p) ^ 2 = (y₂.num : ZMod p) ^ 2 := by
        have h1P := congrArg (Int.cast : ℤ → ZMod p) hc₁
        have h2P' := congrArg (Int.cast : ℤ → ZMod p) hc₂
        push_cast at h1P h2P'
        rw [h1P, h2P', hxP]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sqP with hy_eqP | hy_negP
      · -- y₁ ≡ y₂ mod p -> check P₁ - P₂ has non-integral x or y = 0 -> 2-torsion collision
        by_cases hyP0 : (y₁.num : ZMod p) = 0
        · -- Both y₁ ≡ 0 and y₂ ≡ 0 mod p! By two_tors_mod, y₁ = 0 and y₂ = 0!
          have hy10 : y₁.num = 0 := two_tors_mod x₁.num y₁.num
            (by simpa [← hx1_eq, ← hy1_eq] using h₁) (by simp) (by simp)
            (by simpa [← hx1_eq, ← hy1_eq] using hdbl) hyP0
          have hy20 : y₂.num = 0 := two_tors_mod x₂.num y₂.num
            (by simpa [← hx2_eq, ← hy2_eq] using h₂) (by simp) (by simp)
            (by simpa [← hx2_eq, ← hy2_eq] using hdbl₂)
            (by rw [← hy_eqP]; exact hyP0)
          have hx1_fac : x₁.num * (x₁.num - n) * (x₁.num + n) = 0 := by
            rw [hy10] at hc₁; linear_combination -hc₁
          have hx2_fac : x₂.num * (x₂.num - n) * (x₂.num + n) = 0 := by
            rw [hy20] at hc₂; linear_combination -hc₂
          apply hX
          rw [hx1_eq, hx2_eq]
          rcases mul_eq_zero.mp hx1_fac with h1' | h1'
          · rcases mul_eq_zero.mp h1' with h1a | h1b
            · rcases mul_eq_zero.mp hx2_fac with h2' | h2'
              · rcases mul_eq_zero.mp h2' with h2a | h2b
                · rw [h1a, h2a]
                · rw [h1a, sub_eq_zero.mp h2b] at hxP; push_cast at hxP; exact absurd hxP.symm hnP
              · rw [h1a, eq_neg_of_add_eq_zero_left h2'] at hxP
                push_cast at hxP; exact absurd hxP.symm (neg_ne_zero.mpr hnP)
            · have h1an : x₁.num = n := sub_eq_zero.mp h1b
              rcases mul_eq_zero.mp hx2_fac with h2' | h2'
              · rcases mul_eq_zero.mp h2' with h2a | h2b
                · rw [h1an, h2a] at hxP; push_cast at hxP; exact absurd hxP hnP
                · rw [h1an, sub_eq_zero.mp h2b]
              · rw [h1an, eq_neg_of_add_eq_zero_left h2'] at hxP
                push_cast at hxP
                exfalso; apply h2P
                have : (2 : ZMod p) * (n : ZMod p) = 0 := by linear_combination hxP
                exact (mul_eq_zero.mp this).resolve_right hnP
          · have h1an : x₁.num = -n := eq_neg_of_add_eq_zero_left h1'
            rcases mul_eq_zero.mp hx2_fac with h2' | h2'
            · rcases mul_eq_zero.mp h2' with h2a | h2b
              · rw [h1an, h2a] at hxP; push_cast at hxP; exact absurd hxP (neg_ne_zero.mpr hnP)
              · rw [h1an, sub_eq_zero.mp h2b] at hxP
                push_cast at hxP
                exfalso; apply h2P
                have : (2 : ZMod p) * (n : ZMod p) = 0 := by linear_combination -hxP
                exact (mul_eq_zero.mp this).resolve_right hnP
            · rw [h1an, eq_neg_of_add_eq_zero_left h2']
        · -- P₁ - P₂ = .some x₁ y₁ + .some x₂ (-y₂) has slope (y₁ + y₂)/(x₁ - x₂) with p ∣ (x₁ - x₂), p ∤ (y₁ + y₂)
          have hy2_eqP : (y₂.num : ZMod p) = (y₁.num : ZMod p) := hy_eqP.symm
          have hysumP : ((y₁.num + y₂.num : ℤ) : ZMod p) ≠ 0 := by
            push_cast; rw [hy2_eqP, ← two_mul]; exact mul_ne_zero h2P hyP0
          have hxsubP : ((x₁.num - x₂.num : ℤ) : ZMod p) = 0 := by push_cast; rw [hxP]; ring
          rcases hsub with h0 | ⟨xs, ys, hs, hseq, hxs, _⟩
          · exfalso
            rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
              WeierstrassCurve.Affine.Point.add_of_X_ne hX] at h0
            cases h0
          · have hadd_sub_x : xs = (En (n : ℚ)).toAffine.addX x₁ x₂
                ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ ((En (n : ℚ)).toAffine.negY x₂ y₂)) := by
              have h := hseq.symm
              rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
                WeierstrassCurve.Affine.Point.add_of_X_ne hX,
                WeierstrassCurve.Affine.Point.some.injEq] at h
              exact h.1
            have hxs_val : 0 ≤ padicValRat p xs := by
              have hx_int : xs = (xs.num : ℚ) := by rw [← Rat.num_div_den xs, hxs]; simp
              rw [hx_int]; exact padicValRat_int_nonneg (p := p) xs.num
            have hdiff0 : (x₁.num - x₂.num : ℚ) ≠ 0 := by
              intro h0; apply hX; rw [hx1_eq, hx2_eq]; linarith
            have hdiffZ0 : x₁.num - x₂.num ≠ 0 := by
              intro h0; apply hdiff0; exact_mod_cast h0
            have hsl_val : padicValRat p ((y₁ + y₂) / (x₁ - x₂)) < 0 := by
              have hnum_eq : y₁ + y₂ = ((y₁.num + y₂.num : ℤ) : ℚ) := by
                conv_lhs => rw [hy1_eq, hy2_eq]
                push_cast; ring
              have hden_eq : x₁ - x₂ = ((x₁.num - x₂.num : ℤ) : ℚ) := by
                conv_lhs => rw [hx1_eq, hx2_eq]
                push_cast; ring
              rw [hnum_eq, hden_eq, padicValRat.div (by
                  intro h0; apply hysumP; have : y₁.num + y₂.num = 0 := Int.cast_eq_zero.mp h0; simp [this])
                  (Int.cast_ne_zero.mpr hdiffZ0)]
              have hnum_v : padicValRat p ((y₁.num + y₂.num : ℤ) : ℚ) = 0 := by
                rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd, Nat.cast_zero]
                intro hd; exact hysumP ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd)
              have hden_pos : 0 < padicValRat p ((x₁.num - x₂.num : ℤ) : ℚ) :=
                padicValRat_int_pos_of_dvd hp_prime hdiffZ0
                  ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hxsubP)
              omega
            have haddX_val : padicValRat p (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) < 0 := by
              have hlt : padicValRat p (((y₁ + y₂) / (x₁ - x₂)) ^ 2) <
                  padicValRat p (-(x₁ + x₂)) := by
                rw [padicValRat.pow, padicValRat.neg]
                push_cast
                by_cases hxsum0 : x₁ + x₂ = 0
                · simp [hxsum0]; omega
                · have hge0 : 0 ≤ padicValRat p (x₁ + x₂) := by
                    rw [hx1_eq, hx2_eq]
                    exact_mod_cast padicValRat_int_nonneg (p := p) (x₁.num + x₂.num)
                  omega
              have hne_tot : (((y₁ + y₂) / (x₁ - x₂)) ^ 2 + -(x₁ + x₂)) ≠ 0 := by
                intro h0
                have h2eq : ((y₁ + y₂) / (x₁ - x₂)) ^ 2 = x₁ + x₂ := by linarith
                by_cases hxsum0 : x₁ + x₂ = 0
                · rw [hxsum0, sq_eq_zero_iff] at h2eq
                  rw [h2eq, padicValRat.zero] at hsl_val; omega
                · have hge0 : 0 ≤ padicValRat p (x₁ + x₂) := by
                    rw [hx1_eq, hx2_eq]; exact_mod_cast padicValRat_int_nonneg (p := p) (x₁.num + x₂.num)
                  have hv := congrArg (padicValRat p) h2eq
                  rw [padicValRat.pow] at hv
                  push_cast at hv
                  omega
              have hadd_v : padicValRat p (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
                  2 * padicValRat p ((y₁ + y₂) / (x₁ - x₂)) := by
                by_cases hxsum0 : x₁ + x₂ = 0
                · rw [show ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ =
                      ((y₁ + y₂) / (x₁ - x₂)) ^ 2 by linarith, padicValRat.pow]
                  push_cast; rfl
                · rw [show ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ =
                      ((y₁ + y₂) / (x₁ - x₂)) ^ 2 + -(x₁ + x₂) from by ring,
                      padicValRat.add_eq_of_lt hne_tot (pow_ne_zero 2 (fun h => by rw [h, padicValRat.zero] at hsl_val; omega))
                        (neg_ne_zero.mpr hxsum0) hlt, padicValRat.pow]
                  push_cast; rfl
              omega
            have hslope_eq : (En (n : ℚ)).toAffine.addX x₁ x₂
                ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ ((En (n : ℚ)).toAffine.negY x₂ y₂)) =
                ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
              simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hX]
            rw [hadd_sub_x, hslope_eq] at hxs_val
            omega
      · -- y₁ ≡ -y₂ mod p -> check P₁ + P₂ has non-integral x or y = 0!
        by_cases hyP0 : (y₁.num : ZMod p) = 0
        · have hy20 : (y₂.num : ZMod p) = 0 := by
            rw [hyP0] at hy_negP
            exact neg_eq_zero.mp hy_negP.symm
          have hy1_zero : y₁.num = 0 := two_tors_mod x₁.num y₁.num
            (by simpa [← hx1_eq, ← hy1_eq] using h₁) (by simp) (by simp)
            (by simpa [← hx1_eq, ← hy1_eq] using hdbl) hyP0
          have hy2_zero : y₂.num = 0 := two_tors_mod x₂.num y₂.num
            (by simpa [← hx2_eq, ← hy2_eq] using h₂) (by simp) (by simp)
            (by simpa [← hx2_eq, ← hy2_eq] using hdbl₂) hy20
          have hx1_fac : x₁.num * (x₁.num - n) * (x₁.num + n) = 0 := by
            rw [hy1_zero] at hc₁; linear_combination -hc₁
          have hx2_fac : x₂.num * (x₂.num - n) * (x₂.num + n) = 0 := by
            rw [hy2_zero] at hc₂; linear_combination -hc₂
          apply hX; rw [hx1_eq, hx2_eq]
          rcases mul_eq_zero.mp hx1_fac with h1' | h1'
          · rcases mul_eq_zero.mp h1' with h1a | h1b
            · rcases mul_eq_zero.mp hx2_fac with h2' | h2'
              · rcases mul_eq_zero.mp h2' with h2a | h2b
                · rw [h1a, h2a]
                · rw [h1a, sub_eq_zero.mp h2b] at hxP; push_cast at hxP; exact absurd hxP.symm hnP
              · rw [h1a, eq_neg_of_add_eq_zero_left h2'] at hxP
                push_cast at hxP; exact absurd hxP.symm (neg_ne_zero.mpr hnP)
            · have h1an : x₁.num = n := sub_eq_zero.mp h1b
              rcases mul_eq_zero.mp hx2_fac with h2' | h2'
              · rcases mul_eq_zero.mp h2' with h2a | h2b
                · rw [h1an, h2a] at hxP; push_cast at hxP; exact absurd hxP hnP
                · rw [h1an, sub_eq_zero.mp h2b]
              · rw [h1an, eq_neg_of_add_eq_zero_left h2'] at hxP
                push_cast at hxP
                exfalso; apply h2P; exact (mul_eq_zero.mp (by linear_combination hxP : (2 : ZMod p) * (n : ZMod p) = 0)).resolve_right hnP
          · have h1an : x₁.num = -n := eq_neg_of_add_eq_zero_left h1'
            rcases mul_eq_zero.mp hx2_fac with h2' | h2'
            · rcases mul_eq_zero.mp h2' with h2a | h2b
              · rw [h1an, h2a] at hxP; push_cast at hxP; exact absurd hxP (neg_ne_zero.mpr hnP)
              · rw [h1an, sub_eq_zero.mp h2b] at hxP
                push_cast at hxP
                exfalso; apply h2P; exact (mul_eq_zero.mp (by linear_combination -hxP : (2 : ZMod p) * (n : ZMod p) = 0)).resolve_right hnP
            · rw [h1an, eq_neg_of_add_eq_zero_left h2']
        · have hy2_eqP : (y₂.num : ZMod p) = -(y₁.num : ZMod p) := by rw [hy_negP, neg_neg]
          have hydiffP : ((y₁.num - y₂.num : ℤ) : ZMod p) ≠ 0 := by
            push_cast; rw [hy2_eqP, show (y₁.num : ZMod p) - -(y₁.num : ZMod p) = 2 * (y₁.num : ZMod p) by ring]
            exact mul_ne_zero h2P hyP0
          have hxsubP : ((x₁.num - x₂.num : ℤ) : ZMod p) = 0 := by push_cast; rw [hxP]; ring
          have hadd_p : (Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ :
              (En (n : ℚ)).toAffine.Point) = .some _ _ _ :=
            WeierstrassCurve.Affine.Point.add_of_X_ne hX
          rcases h12 with h0 | ⟨xs, ys, hs, hseq, hxs, _⟩
          · rw [hadd_p] at h0; cases h0
          · rw [hseq, WeierstrassCurve.Affine.Point.some.injEq] at hadd_p
            have hxs_val : 0 ≤ padicValRat p xs := by
              have hx_int : xs = (xs.num : ℚ) := by rw [← Rat.num_div_den xs, hxs]; simp
              rw [hx_int]; exact padicValRat_int_nonneg (p := p) xs.num
            have hdiff0 : (x₁.num - x₂.num : ℚ) ≠ 0 := fun h0 => by
              apply hX; rw [hx1_eq, hx2_eq]; linarith
            have hdiffZ0 : x₁.num - x₂.num ≠ 0 := fun h0 => hdiff0 (by exact_mod_cast h0)
            have hsl_val : padicValRat p ((y₁ - y₂) / (x₁ - x₂)) < 0 := by
              have hnum_eq : y₁ - y₂ = ((y₁.num - y₂.num : ℤ) : ℚ) := by
                conv_lhs => rw [hy1_eq, hy2_eq]
                push_cast; ring
              have hden_eq : x₁ - x₂ = ((x₁.num - x₂.num : ℤ) : ℚ) := by
                conv_lhs => rw [hx1_eq, hx2_eq]
                push_cast; ring
              rw [hnum_eq, hden_eq, padicValRat.div (by
                  intro h0; apply hydiffP; have : y₁.num - y₂.num = 0 := Int.cast_eq_zero.mp h0; simp [this])
                  (Int.cast_ne_zero.mpr hdiffZ0)]
              have hnum_v : padicValRat p ((y₁.num - y₂.num : ℤ) : ℚ) = 0 := by
                rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd, Nat.cast_zero]
                intro hd; exact hydiffP ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd)
              have hden_pos : 0 < padicValRat p ((x₁.num - x₂.num : ℤ) : ℚ) :=
                padicValRat_int_pos_of_dvd hp_prime hdiffZ0
                  ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hxsubP)
              omega
            have haddX_val : padicValRat p (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) < 0 := by
              have hlt : padicValRat p (((y₁ - y₂) / (x₁ - x₂)) ^ 2) <
                  padicValRat p (-(x₁ + x₂)) := by
                rw [padicValRat.pow, padicValRat.neg]
                push_cast
                by_cases hxsum0 : x₁ + x₂ = 0
                · simp [hxsum0]; omega
                · have hge0 : 0 ≤ padicValRat p (x₁ + x₂) := by
                    rw [hx1_eq, hx2_eq]; exact_mod_cast padicValRat_int_nonneg (p := p) (x₁.num + x₂.num)
                  omega
              have hne_tot : (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + -(x₁ + x₂)) ≠ 0 := by
                intro h0
                have h2eq : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 = x₁ + x₂ := by linarith
                by_cases hxsum0 : x₁ + x₂ = 0
                · rw [hxsum0, sq_eq_zero_iff] at h2eq
                  rw [h2eq, padicValRat.zero] at hsl_val; omega
                · have hge0 : 0 ≤ padicValRat p (x₁ + x₂) := by
                    rw [hx1_eq, hx2_eq]; exact_mod_cast padicValRat_int_nonneg (p := p) (x₁.num + x₂.num)
                  have hv := congrArg (padicValRat p) h2eq
                  rw [padicValRat.pow] at hv
                  push_cast at hv
                  omega
              have hadd_v : padicValRat p (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) =
                  2 * padicValRat p ((y₁ - y₂) / (x₁ - x₂)) := by
                by_cases hxsum0 : x₁ + x₂ = 0
                · rw [show ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ =
                      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 by linarith, padicValRat.pow]
                  push_cast; rfl
                · rw [show ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ =
                      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + -(x₁ + x₂) from by ring,
                      padicValRat.add_eq_of_lt hne_tot (pow_ne_zero 2 (fun h => by rw [h, padicValRat.zero] at hsl_val; omega))
                        (neg_ne_zero.mpr hxsum0) hlt, padicValRat.pow]
                  push_cast; rfl
              omega
            have hslope_eq : (En (n : ℚ)).toAffine.addX x₁ x₂
                ((En (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂) =
                ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
              simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope, hX]
            rw [hadd_p.1, hslope_eq] at hxs_val
            omega
    · have hadd_p : (Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ :
          (En (n : ℚ)).toAffine.Point) = .some _ _ _ :=
        WeierstrassCurve.Affine.Point.add_of_X_ne hX
      rcases h12 with h0 | ⟨xs, ys, hs, hseq, hxs, hys⟩
      · rw [hadd_p] at h0; cases h0
      · rw [hseq]
        rw [hseq, WeierstrassCurve.Affine.Point.some.injEq] at hadd_p
        simp only [redMod, hx₁, hy₁, hx₂, hy₂, hxs, hys, ↓reduceDIte]
        rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxP,
            WeierstrassCurve.Affine.Point.some.injEq]
        have hxs_eq : xs = (xs.num : ℚ) := by rw [← Rat.num_div_den xs, hxs]; simp
        have hys_eq : ys = (ys.num : ℚ) := by rw [← Rat.num_div_den ys, hys]; simp
        have hdiff0 : (x₁.num - x₂.num : ℚ) ≠ 0 := fun h0 => by
          apply hX; rw [hx1_eq, hx2_eq]; linarith
        have hdiffP : (x₁.num : ZMod p) - (x₂.num : ZMod p) ≠ 0 := sub_ne_zero.mpr hxP
        have hdiff_Q : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hX
        have hx_idQ : ((xs.num : ℚ)) * ((x₁.num - x₂.num : ℤ) : ℚ) ^ 2 =
            ((y₁.num - y₂.num : ℤ) : ℚ) ^ 2 -
              ((x₁.num + x₂.num : ℤ) : ℚ) * ((x₁.num - x₂.num : ℤ) : ℚ) ^ 2 := by
          have hcalc_Q : xs * (x₁ - x₂) ^ 2 = (y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2 := by
            rw [hadd_p.1]
            simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.slope, hX, ↓reduceIte]
            field_simp [hdiff_Q]; ring
          push_cast
          rw [← hxs_eq, ← hx1_eq, ← hy1_eq, ← hx2_eq, ← hy2_eq]
          exact hcalc_Q
        have hx_idZ : xs.num * (x₁.num - x₂.num) ^ 2 =
            (y₁.num - y₂.num) ^ 2 - (x₁.num + x₂.num) * (x₁.num - x₂.num) ^ 2 := by
          exact_mod_cast hx_idQ
        have hx_idP : (xs.num : ZMod p) =
            ((EnZMod (n : ZMod p)).toAffine.addX (x₁.num : ZMod p) (x₂.num : ZMod p)
              ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₂.num : ZMod p)
                (y₁.num : ZMod p) (y₂.num : ZMod p))) := by
          have h1 := congrArg (Int.cast : ℤ → ZMod p) hx_idZ
          push_cast at h1
          simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hxP]
          field_simp [hdiffP]
          linear_combination h1
        have hy_idQ : ((ys.num : ℚ)) * ((x₁.num - x₂.num : ℤ) : ℚ) =
            ((y₁.num - y₂.num : ℤ) : ℚ) * ((x₁.num : ℚ) - (xs.num : ℚ)) -
              (y₁.num : ℚ) * ((x₁.num - x₂.num : ℤ) : ℚ) := by
          have hcalc_Q : ys * (x₁ - x₂) = (y₁ - y₂) * (x₁ - xs) - y₁ * (x₁ - x₂) := by
            rw [hadd_p.2, hadd_p.1]
            simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
              WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, hX, ↓reduceIte]
            field_simp [hdiff_Q]; ring
          push_cast
          rw [← hys_eq, ← hxs_eq, ← hx1_eq, ← hy1_eq, ← hx2_eq, ← hy2_eq]
          exact hcalc_Q
        have hy_idZ : ys.num * (x₁.num - x₂.num) =
            (y₁.num - y₂.num) * (x₁.num - xs.num) - y₁.num * (x₁.num - x₂.num) := by
          exact_mod_cast hy_idQ
        refine ⟨hx_idP, ?_⟩
        have h1 := congrArg (Int.cast : ℤ → ZMod p) hy_idZ
        push_cast at h1
        have haddY_P : (EnZMod (n : ZMod p)).toAffine.addY (x₁.num : ZMod p) (x₂.num : ZMod p) (y₁.num : ZMod p)
            ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₂.num : ZMod p) (y₁.num : ZMod p) (y₂.num : ZMod p)) =
            ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₂.num : ZMod p) (y₁.num : ZMod p) (y₂.num : ZMod p)) *
              ((x₁.num : ZMod p) - (EnZMod (n : ZMod p)).toAffine.addX (x₁.num : ZMod p) (x₂.num : ZMod p)
                ((EnZMod (n : ZMod p)).toAffine.slope (x₁.num : ZMod p) (x₂.num : ZMod p) (y₁.num : ZMod p) (y₂.num : ZMod p))) -
              (y₁.num : ZMod p) := by
          simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
          ring
        rw [haddY_P, ← hx_idP]
        simp only [WeierstrassCurve.Affine.slope, hxP, ↓reduceIte]
        field_simp [hdiffP]
        linear_combination h1

theorem En_no_odd_prime_torsion_of_mod_p_two_torsion {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hp2n : ¬ (p : ℤ) ∣ 2 * n)
    (hmod : ∀ R : (EnZMod (n : ZMod p)).toAffine.Point, R + R = 0)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (Q : (En (n : ℚ)).toAffine.Point)
    (hqQ : q • Q = 0) : Q = 0 := by
  by_contra hQ0
  have hInt : ∀ R : (En (n : ℚ)).toAffine.Point, q • R = 0 →
      R = 0 ∨ ∃ x y h, R = .some x y h ∧ x.den = 1 ∧ y.den = 1 := by
    intro R hqR
    rcases R with _ | ⟨x, y, h⟩
    · left; rfl
    · right
      obtain ⟨hx, hy⟩ := isInt_of_odd_prime_order hn hq hq2 (WeierstrassCurve.Affine.Point.some_ne_zero _) hqR rfl
      exact ⟨x, y, h, rfl, hx, hy⟩
  have hInt_all : ∀ k : ℤ, ∀ R : (En (n : ℚ)).toAffine.Point, R = k • Q →
      R = 0 ∨ ∃ x y h, R = .some x y h ∧ x.den = 1 ∧ y.den = 1 := by
    intro k R hkR
    refine hInt R ?_
    rw [hkR]
    calc
      q • (k • Q) = (q : ℤ) • (k • Q) := (natCast_zsmul _ q).symm
      _ = ((q : ℤ) * k) • Q := (mul_zsmul Q (q : ℤ) k).symm
      _ = k • ((q : ℤ) • Q) := by rw [mul_comm, mul_zsmul]
      _ = 0 := by rw [natCast_zsmul, hqQ, zsmul_zero]
  have hred_mul : ∀ m : ℕ, redMod hp2 hp2n (m • Q) = m • redMod hp2 hp2n Q := by
    intro m
    induction m with
    | zero => simp [redMod]
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, ← ih]
      refine redMod_add_of_integral hp2 hp2n
        (hInt_all m _ (natCast_zsmul Q m).symm)
        (hInt_all 1 _ (one_zsmul Q).symm)
        (hInt_all (m + 1 : ℤ) _ (by rw [add_zsmul, one_zsmul, natCast_zsmul]))
        (hInt_all (m - 1 : ℤ) _ (by rw [sub_zsmul, one_zsmul, natCast_zsmul, sub_eq_add_neg]))
        (hInt_all (2 * m : ℤ) _ (by rw [mul_zsmul, two_zsmul, natCast_zsmul]))
        (hInt_all 2 _ (by rw [two_zsmul]))
  have hqR : q • redMod hp2 hp2n Q = 0 := by
    rw [← hred_mul q, hqQ]
    rfl
  have h2R : 2 • redMod hp2 hp2n Q = 0 := by
    rw [two_nsmul]
    exact hmod (redMod hp2 hp2n Q)
  have hR0 : redMod hp2 hp2n Q = 0 := by
    have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
    have h2_z : (2 : ℤ) • redMod hp2 hp2n Q = 0 := by
      rw [show (2 : ℤ) • redMod hp2 hp2n Q = (2 : ℕ) • redMod hp2 hp2n Q from natCast_zsmul _ 2]
      exact h2R
    have hq_z : (q : ℤ) • redMod hp2 hp2n Q = 0 := by
      rw [natCast_zsmul]; exact hqR
    have h1 : (Nat.gcd 2 q : ℤ) • redMod hp2 hp2n Q = 0 := by
      have hbez : ((Nat.gcd 2 q : ℕ) : ℤ) = (2 : ℤ) * Nat.gcdA 2 q + (q : ℤ) * Nat.gcdB 2 q := by
        have := Nat.gcd_eq_gcd_ab 2 q
        push_cast at this
        exact this
      calc
        (Nat.gcd 2 q : ℤ) • redMod hp2 hp2n Q
            = ((2 : ℤ) * Nat.gcdA 2 q + (q : ℤ) * Nat.gcdB 2 q) • redMod hp2 hp2n Q := by
              rw [hbez]
        _ = Nat.gcdA 2 q • ((2 : ℤ) • redMod hp2 hp2n Q) +
              Nat.gcdB 2 q • ((q : ℤ) • redMod hp2 hp2n Q) := by
              rw [add_zsmul, mul_comm (2 : ℤ) (Nat.gcdA 2 q), mul_comm (q : ℤ) (Nat.gcdB 2 q),
                mul_zsmul, mul_zsmul]
        _ = 0 := by rw [h2_z, hq_z, zsmul_zero, zsmul_zero, add_zero]
    rw [hcop.gcd_eq_one, Nat.cast_one, one_zsmul] at h1
    exact h1
  rcases hInt Q hqQ with h0 | ⟨x, y, h, rfl, hx, hy⟩
  · exact hQ0 h0
  · simp only [redMod, hx, hy, ↓reduceDIte] at hR0
    cases hR0

theorem En_all_two_torsion_of_rank_zero_and_mod_p {n : ℤ} (hn : 0 < n)
    (hrank : mwRank n = 0) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp2n : ¬ (p : ℤ) ∣ 2 * n)
    (hmod : ∀ R : (EnZMod (n : ZMod p)).toAffine.Point, R + R = 0)
    (P : (En (n : ℚ)).toAffine.Point) : P + P = 0 := by
  have : Module.Finite ℤ ((En (n : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil n hn.ne')
  have hfin : ∀ Q : (En (n : ℚ)).toAffine.Point, ∃ m : ℤ, m ≠ 0 ∧ m • Q = 0 :=
    (Module.finrank_eq_zero_iff.mp hrank)
  obtain ⟨m, hm0, hmP⟩ := hfin P
  let mN : ℕ := m.natAbs
  have hmN_pos : 0 < mN := Int.natAbs_pos.mpr hm0
  have hmNP : mN • P = 0 := by
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · have : (mN : ℤ) • P = 0 := by
        rw [← hm_eq]
        exact hmP
      rwa [natCast_zsmul] at this
    · have hneg : (mN : ℤ) • P = -(m • P) := by
        rw [hm_eq, neg_zsmul, neg_neg]
      have : (mN : ℤ) • P = 0 := by rw [hneg, hmP, neg_zero]
      rwa [natCast_zsmul] at this
  -- Factor mN = 2 ^ k * d with d odd
  have hfac : ∀ a : ℕ, 0 < a → ∃ k d : ℕ, 0 < d ∧ d % 2 = 1 ∧ a = 2 ^ k * d := by
    intro a ha
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases ha2 : a % 2 = 0
      · obtain ⟨a', rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
        obtain ⟨k, d, hd_pos, hd_odd, ha'⟩ := ih a' (by omega) (by omega)
        exact ⟨k + 1, d, hd_pos, hd_odd, by rw [ha', pow_succ']; ring⟩
      · exact ⟨0, a, ha, by omega, by simp⟩
  obtain ⟨k, d, hd_pos, hd_odd, hmN_eq⟩ := hfac mN hmN_pos
  have hd2_pow : (2 ^ k) • (d • P) = 0 := by
    rw [← mul_nsmul, mul_comm d (2 ^ k), ← hmN_eq]
    exact hmNP
  have hdP_two : (d • P) + (d • P) = 0 :=
    En_two_pow_torsion_is_two_torsion hn k (d • P) hd2_pow
  have h2P_d : d • (P + P) = 0 := by
    calc
      d • (P + P) = d • (2 • P) := by rw [two_nsmul]
      _ = (2 * d) • P := by rw [← mul_nsmul, mul_comm 2 d]
      _ = 2 • (d • P) := by rw [mul_comm 2 d, mul_nsmul]
      _ = (d • P) + (d • P) := two_nsmul (d • P)
      _ = 0 := hdP_two
  -- Any odd-order point vanishes, by factoring d into odd primes
  have hodd_vanish : ∀ d' : ℕ, d' % 2 = 1 → ∀ Q : (En (n : ℚ)).toAffine.Point,
      d' • Q = 0 → Q = 0 := by
    intro d' hd'_odd Q hd'Q
    induction d' using Nat.strong_induction_on generalizing Q with
    | ind d' ih =>
      rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
      · omega
      · by_cases hd'1 : d' = 1
        · subst hd'1; simpa using hd'Q
        · let q := d'.minFac
          have hq_prime : q.Prime := Nat.minFac_prime hd'1
          have hq_dvd : q ∣ d' := Nat.minFac_dvd d'
          have hq2 : q ≠ 2 := fun h2 => by
            rw [h2] at hq_dvd; obtain ⟨c, hc⟩ := hq_dvd; omega
          obtain ⟨d'', hd''_eq⟩ := hq_dvd
          have hd''_odd : d'' % 2 = 1 := by
            by_contra he
            have : 2 ∣ d' := by rw [hd''_eq]; exact dvd_mul_of_dvd_right (by omega : 2 ∣ d'') q
            omega
          have hq_dQ : q • (d'' • Q) = 0 := by
            rw [← mul_nsmul, mul_comm d'' q, ← hd''_eq]; exact hd'Q
          have hd''Q0 : d'' • Q = 0 :=
            En_no_odd_prime_torsion_of_mod_p_two_torsion hn.ne' hp2 hp2n hmod hq_prime hq2
              (d'' • Q) hq_dQ
          exact ih d'' (by
            have hq2' : 2 ≤ q := hq_prime.two_le
            have hd''_pos : 0 < d'' := Nat.pos_of_mul_pos_left (hd''_eq ▸ hd'_pos)
            nlinarith) hd''_odd Q hd''Q0
  exact hodd_vanish d hd_odd (P + P) h2P_d

private lemma mod3_E2_curve_y_eq_zero :
    ∀ (x y : ZMod 3), y ^ 2 = x ^ 3 - (2 : ZMod 3) ^ 2 * x → y = 0 := by
  decide

private lemma mod3_E2_two_torsion
    (R : (EnZMod (2 : ZMod 3)).toAffine.Point) : R + R = 0 := by
  rcases R with _ | ⟨x, y, hns⟩
  · exact zero_add 0
  · have hcurve := (EnZMod_equation_iff (2 : ZMod 3) x y).mp hns.1
    have hy0 : y = 0 := mod3_E2_curve_y_eq_zero x y hcurve
    subst hy0
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]

private lemma mod5_E3_curve_y_eq_zero :
    ∀ (x y : ZMod 5), y ^ 2 = x ^ 3 - (3 : ZMod 5) ^ 2 * x → y = 0 := by
  decide

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma mod5_E3_two_torsion
    (R : (EnZMod (3 : ZMod 5)).toAffine.Point) : R + R = 0 := by
  rcases R with _ | ⟨x, y, hns⟩
  · exact zero_add 0
  · have hcurve := (EnZMod_equation_iff (3 : ZMod 5) x y).mp hns.1
    have hy0 : y = 0 := mod5_E3_curve_y_eq_zero x y hcurve
    subst hy0
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp [EnZMod, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]

/-- Every rational point on `E_2 : y^2 = x^3 - 4 x` is `2`-torsion. -/
theorem En2_two_torsion_all (P : (En (2 : ℚ)).toAffine.Point) : P + P = 0 :=
  En_all_two_torsion_of_rank_zero_and_mod_p (n := 2) (by norm_num) mwRank_2_eq_zero
    (p := 3) (by decide) (by decide) mod3_E2_two_torsion P

/-- **`|E_2(ℚ)| = 4`**: `E_2(ℚ)` consists solely of the 4 `2`-torsion points. -/
theorem En2_card_eq_four : Nat.card ((En (2 : ℚ)).toAffine.Point) = 4 := by
  let e : (En (2 : ℚ)).toAffine.Point ≃ { P : (En (2 : ℚ)).toAffine.Point // P + P = 0 } :=
    { toFun := fun P => ⟨P, En2_two_torsion_all P⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e]
  exact En_two_torsion_card (by norm_num : (2 : ℚ) ≠ 0)

/-- **`n = 2` is not a congruent number**. -/
theorem not_isCongruentNumber_two : ¬ IsCongruentNumber 2 := by
  rw [congruent_iff_exists_non_two_torsion 2 (by norm_num)]
  rintro ⟨P, hP⟩
  exact hP (En2_two_torsion_all P)

/-- Every rational point on `E_3 : y^2 = x^3 - 9 x` is `2`-torsion. -/
theorem En3_two_torsion_all (P : (En (3 : ℚ)).toAffine.Point) : P + P = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact En_all_two_torsion_of_rank_zero_and_mod_p (n := 3) (by norm_num) mwRank_3_eq_zero
    (p := 5) (by decide) (by decide) mod5_E3_two_torsion P

/-- **`|E_3(ℚ)| = 4`**: `E_3(ℚ)` consists solely of the 4 `2`-torsion points. -/
theorem En3_card_eq_four : Nat.card ((En (3 : ℚ)).toAffine.Point) = 4 := by
  let e : (En (3 : ℚ)).toAffine.Point ≃ { P : (En (3 : ℚ)).toAffine.Point // P + P = 0 } :=
    { toFun := fun P => ⟨P, En3_two_torsion_all P⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e]
  exact En_two_torsion_card (by norm_num : (3 : ℚ) ≠ 0)

/-- **`n = 3` is not a congruent number**. -/
theorem not_isCongruentNumber_three : ¬ IsCongruentNumber 3 := by
  rw [congruent_iff_exists_non_two_torsion 3 (by norm_num)]
  rintro ⟨P, hP⟩
  exact hP (En3_two_torsion_all P)

end NoOddTorsionAndNonCongruence

end Bsd389a1
