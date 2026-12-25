import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Bsd389a1.MoreInfiniteNonCongruentFamilies
import Bsd389a1.InfiniteRankZeroFamily

/-!
# Universal Infinite-Family Rank Upper Bounds

Proves universal 2-isogeny descent rank upper bounds for every odd prime `p`
and every `2 * p` with `p ≡ 3 (mod 4)`:
- `mwRank_prime_mod_eight_eq_five_le_one`: `mwRank p ≤ 1` for prime `p ≡ 5 (mod 8)`
- `mwRank_prime_mod_eight_eq_seven_le_one`: `mwRank p ≤ 1` for prime `p ≡ 7 (mod 8)`
- `mwRank_prime_mod_eight_eq_one_le_two`: `mwRank p ≤ 2` for prime `p ≡ 1 (mod 8)`
- `mwRank_two_mul_prime_mod_four_eq_three_le_one`: `mwRank (2 * p) ≤ 1` for prime `p ≡ 3 (mod 4)`
- `mwRank_odd_prime_le_two`: `mwRank p ≤ 2` for every odd prime `p`
-/

namespace Bsd389a1

open WeierstrassCurve

section InfiniteRankOneUpperBounds

private lemma alphaHom_prime_mem_Q_S_2' {p : ℕ} (hp : p.Prime)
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

private lemma alphaDualHom_prime_mem_Q_S_2 {p : ℕ} (hp : p.Prime)
    (Q : (EnDual (p : ℚ)).toAffine.Point) :
    (alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0) Q).toMul ∈
      Q_S_2 ({2, p} : Finset ℕ) := by
  intro q hq hq_ne
  have hmem := alphaDualHom_mem_Q_S_2 (n := (p : ℤ)) (by exact_mod_cast hp.ne_zero) Q
  apply hmem q hq
  intro hs
  apply hq_ne
  rw [supportPrimes, Nat.mem_primeFactors] at hs
  have hdvd : q ∣ 2 * p := by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hs.2.1
  rcases hq.dvd_mul.mp hdvd with h2d | hpd
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d]; simp
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hpd]; simp

private lemma no_primitive_sol_dual_2p_of_prime_mod_eight_eq_five
    {p : ℕ} (hp : Nat.Prime p) (h8 : p % 8 = 5)
    {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * (p : ℤ) * U ^ 4 + 2 * (p : ℤ) * V ^ 4) : False := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpW2 : (p : ℤ) ∣ W ^ 2 := ⟨2 * U ^ 4 + 2 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hpZ.dvd_of_dvd_pow hpW2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq1 : (p : ℤ) * W₁ ^ 2 = 2 * (U ^ 4 + V ^ 4) := by
    apply mul_left_cancel₀ hp0
    linear_combination heq
  have hz := congrArg (Int.cast : ℤ → ZMod p) heq1
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul] at hz
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hp2)
    omega
  have hsum0 : (U : ZMod p) ^ 4 + (V : ZMod p) ^ 4 = 0 := by
    have hmul : (2 : ZMod p) * ((U : ZMod p) ^ 4 + (V : ZMod p) ^ 4) = 0 := by
      linear_combination -hz
    exact (mul_eq_zero.mp hmul).resolve_left h2ne0
  have hV0 : (V : ZMod p) = 0 := by
    by_contra hV_ne
    apply no_fourth_power_eq_neg_one_mod_prime_mod_eight_eq_five p hp h8
      ((U : ZMod p) * (V : ZMod p)⁻¹)
    have hV4 : (V : ZMod p) ^ 4 ≠ 0 := pow_ne_zero 4 hV_ne
    calc ((U : ZMod p) * (V : ZMod p)⁻¹) ^ 4
        = (U : ZMod p) ^ 4 * ((V : ZMod p) ^ 4)⁻¹ := by ring
      _ = (-(V : ZMod p) ^ 4) * ((V : ZMod p) ^ 4)⁻¹ := by
          rw [show (U : ZMod p) ^ 4 = -(V : ZMod p) ^ 4 by linear_combination hsum0]
      _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hV4]
  have hU0 : (U : ZMod p) = 0 := by
    have hU4 : (U : ZMod p) ^ 4 = 0 := by
      rw [hV0, zero_pow (by norm_num : 4 ≠ 0), add_zero] at hsum0
      exact hsum0
    have hU2 : (U : ZMod p) ^ 2 = 0 :=
      mul_self_eq_zero.mp (by linear_combination hU4 : ((U : ZMod p) ^ 2) * ((U : ZMod p) ^ 2) = 0)
    exact mul_self_eq_zero.mp (by linear_combination hU2 : (U : ZMod p) * (U : ZMod p) = 0)
  have hpU : (p : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U p).mp hU0
  have hpV : (p : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V p).mp hV0
  have hunit : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' hpU hpV
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

private lemma card_range_alphaDualHom_prime_mod_eight_eq_five_le_three
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) :
    Nat.card (Set.range (alphaDualHom (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0))) ≤ 3 := by
  let hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne2 : p ≠ 2 := by omega
  let u : Set.range (alphaDualHom hpQ0) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let A := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let target : A := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  let T := { z : A // z ≠ target }
  have hne : ∀ y : Set.range (alphaDualHom hpQ0),
      ((padicParity 2 (QuotientGroup.mk (u y)),
        padicParity p (QuotientGroup.mk (u y))) : A) ≠ target := by
    intro y heq
    obtain ⟨Q, hQ⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alphaDual (p : ℚ) Q) (alphaDual_ne_zero (p : ℚ) Q)) := by
      rw [hu y, ← hQ]; rfl
    have hp_val : ∀ q : ℕ, q.Prime →
        padicParity q (QuotientGroup.mk (Units.mk0 (alphaDual (p : ℚ) Q)
          (alphaDual_ne_zero (p : ℚ) Q))) =
          padicParity q (QuotientGroup.mk (u y)) := fun q _ => congrArg (padicParity q) hmk.symm
    have h2_odd : Odd (padicValRat 2 (alphaDual (p : ℚ) Q)) := by
      rw [← Int.not_even_iff_odd]
      intro hev
      rw [← Units.val_mk0 (alphaDual_ne_zero (p : ℚ) Q),
          ← padicParity_mk_eq_one_iff Nat.prime_two, hp_val 2 Nat.prime_two] at hev
      have h2eq : padicParity 2 (QuotientGroup.mk (u y)) = Multiplicative.ofAdd 1 :=
        congrArg Prod.fst heq
      rw [h2eq] at hev
      exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) hev
    have hp_odd : Odd (padicValRat p (alphaDual (p : ℚ) Q)) := by
      rw [← Int.not_even_iff_odd]
      intro hev
      rw [← Units.val_mk0 (alphaDual_ne_zero (p : ℚ) Q),
          ← padicParity_mk_eq_one_iff hp, hp_val p hp] at hev
      have hpeq : padicParity p (QuotientGroup.mk (u y)) = Multiplicative.ofAdd 1 :=
        congrArg Prod.snd heq
      rw [hpeq] at hev
      exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1) hev
    have hother : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p →
        Even (padicValRat q (alphaDual (p : ℚ) Q)) := by
      intro q hq hq2 hqp
      have hmem := alphaDualHom_prime_mem_Q_S_2 hp Q q hq
        (by simp [Finset.mem_insert, Finset.mem_singleton, hq2, hqp])
      change padicParity q (QuotientGroup.mk _) = 1 at hmem
      rwa [padicParity_mk_eq_one_iff hq, Units.val_mk0] at hmem
    have hpos : 0 < alphaDual (p : ℚ) Q := alphaDual_pos (p : ℚ) hpQ0 Q
    have h2p_pos : (0 : ℚ) < (2 * p : ℕ) := by exact_mod_cast mul_pos (by norm_num : 0 < 2) hp.pos
    have hpos_div : 0 < alphaDual (p : ℚ) Q / ((2 * p : ℕ) : ℚ) := div_pos hpos h2p_pos
    have heven_all : ∀ q : ℕ, q.Prime →
        Even (padicValRat q (alphaDual (p : ℚ) Q / ((2 * p : ℕ) : ℚ))) := by
      intro q hq
      have : Fact q.Prime := ⟨hq⟩
      rw [padicValRat.div (alphaDual_ne_zero (p : ℚ) Q) h2p_pos.ne']
      by_cases hq2 : q = 2
      · subst hq2
        have hv2p : padicValRat 2 ((2 * p : ℕ) : ℚ) = 1 := by
          rw [Nat.cast_mul,
              padicValRat.mul (by norm_num) (by exact_mod_cast hp.ne_zero),
              padicValRat_prime_self' Nat.prime_two,
              show padicValRat 2 (p : ℚ) = 0 from by
                simpa using padicValRat_int_zero_of_not_dvd' Nat.prime_two
                  (fun (hd : (2 : ℤ) ∣ (p : ℤ)) =>
                    hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
                      (Int.natCast_dvd.mp hd)).symm),
              add_zero]
        rw [hv2p]
        obtain ⟨k, hk⟩ := h2_odd
        exact ⟨k, by rw [hk]; ring⟩
      · by_cases hqp : q = p
        · subst hqp
          have hv2p : padicValRat q ((2 * q : ℕ) : ℚ) = 1 := by
            rw [Nat.cast_mul,
                padicValRat.mul (by norm_num) (by exact_mod_cast hq.ne_zero),
                show padicValRat q ((2 : ℕ) : ℚ) = 0 from by
                  simpa using padicValRat_int_zero_of_not_dvd' hq
                    (fun (hd : (q : ℤ) ∣ (2 : ℤ)) =>
                      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
                        (Int.natCast_dvd.mp hd))),
                padicValRat_prime_self' hq, zero_add]
          rw [hv2p]
          obtain ⟨k, hk⟩ := hp_odd
          exact ⟨k, by rw [hk]; ring⟩
        · have hv2p : padicValRat q ((2 * p : ℕ) : ℚ) = 0 := by
            simpa using padicValRat_int_zero_of_not_dvd' hq (fun (hd : (q : ℤ) ∣ ((2 * p : ℕ) : ℤ)) => by
              have hdN : q ∣ 2 * p := Int.natCast_dvd.mp hd
              rcases hq.dvd_mul.mp hdN with h2d | hpd
              · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d)
              · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpd))
          rw [hv2p, sub_zero]
          exact hother q hq hq2 hqp
    have hmk1 : QuotientGroup.mk (Units.mk0 (alphaDual (p : ℚ) Q / ((2 * p : ℕ) : ℚ))
        hpos_div.ne') = (1 : SqClass) := sqClass_eq_one_of_pos_even' hpos_div heven_all
    obtain ⟨r, hr0, hr_eq⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk1
    rw [Units.val_mk0, Units.val_one, one_mul] at hr_eq
    have ha_eq : alphaDual (p : ℚ) Q = ((2 * p : ℕ) : ℚ) * r ^ 2 := by
      rw [← hr_eq]
      field_simp [h2p_pos.ne']
    have hnot_one : ∀ s : ℚ, s ≠ 0 → (1 : ℚ) = ((2 * p : ℕ) : ℚ) * s ^ 2 → False := by
      intro s hs0 hs1
      have : Fact p.Prime := ⟨hp⟩
      have hv := congrArg (padicValRat p) hs1
      rw [padicValRat.mul h2p_pos.ne' (pow_ne_zero 2 hs0),
          Nat.cast_mul,
          padicValRat.mul (by norm_num) (by exact_mod_cast hp.ne_zero),
          show padicValRat p ((2 : ℕ) : ℚ) = 0 from by
            simpa using padicValRat_int_zero_of_not_dvd' hp
              (fun (hd : (p : ℤ) ∣ (2 : ℤ)) =>
                hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                  (Int.natCast_dvd.mp hd))),
          padicValRat_prime_self' hp, padicValRat.pow, padicValRat.one] at hv
      push_cast at hv
      omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (p : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one r hr0 ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one r hr0 ha_eq
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        have hcurve := (EnDual_equation_iff (p : ℚ) X Y).mp hns.1
        have hdc : ((2 * p : ℕ) : ℤ) * ((2 * p : ℕ) : ℤ) = 4 * (p : ℤ) ^ 2 := by
          push_cast; ring
        have h2p_dvd : ∀ k : ℤ, ((2 * p : ℕ) : ℤ) ∣ k ^ 2 → ((2 * p : ℕ) : ℤ) ∣ k := by
          intro k hk
          have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h2k : (2 : ℤ) ∣ k := hp2Z.dvd_of_dvd_pow (dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hk)
          have hpk : (p : ℤ) ∣ k := hpZ.dvd_of_dvd_pow (dvd_trans ⟨(2 : ℤ), by push_cast; ring⟩ hk)
          have hcop2p : IsCoprime (2 : ℤ) (p : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr
              (fun h2p => hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm))
          simpa [Nat.cast_mul] using hcop2p.mul_dvd h2k hpk
        obtain ⟨W, U, V, hcop, heq_int⟩ :=
          dual_sqClass_int_equation' (n := (p : ℤ)) (d := ((2 * p : ℕ) : ℤ))
            (c := ((2 * p : ℕ) : ℤ))
            (by exact_mod_cast h2p_pos.ne') hdc h2p_dvd hX hcurve hr0 ha_eq
        have heq_int' : W ^ 2 = 2 * (p : ℤ) * U ^ 4 + 2 * (p : ℤ) * V ^ 4 := by
          simpa [Nat.cast_mul] using heq_int
        exact no_primitive_sol_dual_2p_of_prime_mod_eight_eq_five hp h8 hcop heq_int'
  let f : Set.range (alphaDualHom hpQ0) → T := fun y =>
    ⟨(padicParity 2 (QuotientGroup.mk (u y)), padicParity p (QuotientGroup.mk (u y))), hne y⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have h' : ((padicParity 2 (QuotientGroup.mk (u y₁)),
        padicParity p (QuotientGroup.mk (u y₁))) : A) =
        (padicParity 2 (QuotientGroup.mk (u y₂)),
        padicParity p (QuotientGroup.mk (u y₂))) := congrArg Subtype.val h
    have hpar2 : padicParity 2 (QuotientGroup.mk (u y₁)) =
        padicParity 2 (QuotientGroup.mk (u y₂)) := congrArg Prod.fst h'
    have hparp : padicParity p (QuotientGroup.mk (u y₁)) =
        padicParity p (QuotientGroup.mk (u y₂)) := congrArg Prod.snd h'
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hu_pos : ∀ y, 0 < (u y : ℚ) := by
      intro y
      obtain ⟨Q, hQ⟩ := y.2
      have hmk : (QuotientGroup.mk (u y) : SqClass) =
          QuotientGroup.mk (Units.mk0 (alphaDual (p : ℚ) Q) (alphaDual_ne_zero (p : ℚ) Q)) := by
        rw [hu y, ← hQ]; rfl
      obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
      rw [Units.val_mk0] at hcu
      rw [hcu]
      exact mul_pos (alphaDual_pos (p : ℚ) hpQ0 Q) (sq_pos_of_ne_zero hc)
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      exact mul_pos (inv_pos.mpr (hu_pos y₁)) (hu_pos y₂)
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
        · obtain ⟨Q₁, hQ₁⟩ := y₁.2
          obtain ⟨Q₂, hQ₂⟩ := y₂.2
          have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 ({2, p} : Finset ℕ) := by
            rw [hu y₁, ← hQ₁]; exact alphaDualHom_prime_mem_Q_S_2 hp Q₁
          have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 ({2, p} : Finset ℕ) := by
            rw [hu y₂, ← hQ₂]; exact alphaDualHom_prime_mem_Q_S_2 hp Q₂
          have hqS : q ∉ ({2, p} : Finset ℕ) := by
            simp [Finset.mem_insert, Finset.mem_singleton, hq2, hqp]
          rw [hq₁ q hq hqS, hq₂ q hq hqS, inv_one, one_mul]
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
  have hcardA : Fintype.card A = 4 := by
    simp only [A, Fintype.card_prod, hcardM]
  classical
  have hcardT : Nat.card T = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcardA]
    simp
  exact hle.trans_eq hcardT

/-- For every prime `p ≡ 5 (mod 8)`, `mwRank p ≤ 1`. -/
theorem mwRank_prime_mod_eight_eq_five_le_one
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 5) : mwRank p ≤ 1 := by
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : Nat.card (Set.range (alphaHom (by exact_mod_cast hpZ0 : (p : ℚ) ≠ 0))) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := p) hpZ0 {p} (alphaHom_prime_mem_Q_S_2' hp)
  have h2 := card_range_alphaDualHom_prime_mod_eight_eq_five_le_three p hp h8
  have hbound : 4 * 2 ^ mwRank p ≤ 12 := by
    calc 4 * 2 ^ mwRank p
        ≤ Nat.card (Set.range (alphaHom (by exact_mod_cast hpZ0 : (p : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by exact_mod_cast hpZ0 : (p : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le p hpZ0
      _ ≤ 4 * 3 := Nat.mul_le_mul h1 h2
      _ = 12 := by norm_num
  have hpow : 2 ^ mwRank p ≤ 3 := by omega
  by_contra hgt
  have hge2 : 2 ≤ mwRank p := by omega
  have h4 : 4 ≤ 2 ^ mwRank p :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ mwRank p := Nat.pow_le_pow_right (by norm_num) hge2
  omega

/-- For every prime `p ≡ 7 (mod 8)`, `mwRank p ≤ 1`. -/
theorem mwRank_prime_mod_eight_eq_seven_le_one
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 7) : mwRank p ≤ 1 := by
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne2 : p ≠ 2 := by omega
  have h1 : Nat.card (Set.range (alphaHom hpQ0)) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := p) hpZ0 {p} (alphaHom_prime_mem_Q_S_2' hp)
  have hdual_mem : ∀ Q : (EnDual (p : ℚ)).toAffine.Point,
      (alphaDualHom hpQ0 Q).toMul ∈ Q_S_2 ({2} : Finset ℕ) := by
    intro Q q hq hq2
    rw [Finset.mem_singleton] at hq2
    by_cases hqp : q = p
    · subst hqp
      change padicParity q (QuotientGroup.mk _) = 1
      rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
      by_contra hodd
      -- Use odd-support decomposition on {2, q} to extract d with q ∣ d
      let S : Finset ℕ := {2, q}
      have hS : ∀ r ∈ S, r.Prime := by
        intro r hr
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> [exact Nat.prime_two; exact hq]
      have hsupp : ∀ Q' : (EnDual (q : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime → r ∉ S →
          Even (padicValRat r (alphaDual (q : ℚ) Q')) := by
        intro Q' r hr hrS
        have hmem := alphaDualHom_prime_mem_Q_S_2 hq Q' r hr hrS
        change padicParity r (QuotientGroup.mk _) = 1 at hmem
        rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hmem
      obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := q) hpZ0 S hS hsupp Q
      let d : ℕ := oddSupportProd S (alphaDual (q : ℚ) Q)
      have hd_pos : 0 < d := oddSupportProd_pos hS _
      have hd_dvd_2q : d ∣ 2 * q := by
        have h1d := oddSupportProd_dvd_prod S (alphaDual (q : ℚ) Q)
        have hprod : ∏ x ∈ S, x = 2 * q := Finset.prod_pair (Ne.symm hq2)
        rwa [hprod] at h1d
      have hqd : q ∣ d := by
        by_contra hq_ndvd
        have h_eq' : alphaDual (q : ℚ) Q = (d : ℚ) * r ^ 2 := ha_eq
        have : Even (padicValRat q (alphaDual (q : ℚ) Q)) := by
          have : Fact q.Prime := ⟨hq⟩
          rw [h_eq', padicValRat.mul (by exact_mod_cast hd_pos.ne') (pow_ne_zero 2 hr0),
              padicValRat.pow]
          have hvd : padicValRat q (d : ℚ) = 0 := by
            simpa using padicValRat_int_zero_of_not_dvd' hq
              (fun (hdZ : (q : ℤ) ∣ (d : ℤ)) => hq_ndvd (Int.natCast_dvd.mp hdZ))
          rw [hvd, zero_add]
          push_cast
          exact ⟨padicValRat q r, two_mul _⟩
        exact hodd this
      rcases Q with _ | ⟨X, Y, hns⟩
      · rw [show (Affine.Point.zero : (EnDual (q : ℚ)).toAffine.Point) = 0 from rfl,
            alphaDual_zero] at ha_eq
        have : Fact q.Prime := ⟨hq⟩
        have hlt := congrArg (padicValRat q) ha_eq
        rw [show oddSupportProd S 1 = d from by
          dsimp only [d]
          rw [show (Affine.Point.zero : (EnDual (q : ℚ)).toAffine.Point) = 0 from rfl,
              alphaDual_zero]] at hlt
        obtain ⟨m, hm_eq⟩ := id hqd
        have hqm : ¬ (q : ℤ) ∣ (m : ℤ) := by
          intro hmZ
          have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
          have hq2_2q : q ^ 2 ∣ 2 * q :=
            dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd_2q
          have hq_2 : q ∣ 2 :=
            (Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa [pow_two, mul_comm] using hq2_2q)
          exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2)
        have hm_pos : 0 < m := by
          by_contra hm0; have hm0' : m = 0 := by omega
          rw [hm0', mul_zero] at hm_eq; omega
        have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by
              rw [hm_eq, Nat.cast_mul]; ring,
            padicValRat.mul (by exact_mod_cast hq.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
            padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
            padicValRat_prime_self' hq,
            show padicValRat q (m : ℚ) = 0 from by
              simpa using padicValRat_int_zero_of_not_dvd' hq hqm,
            padicValRat.pow, padicValRat.one] at hlt
        push_cast at hlt
        omega
      · by_cases hX : X = 0
        · subst hX; rw [alphaDual_some_zero] at ha_eq
          have : Fact q.Prime := ⟨hq⟩
          have hlt := congrArg (padicValRat q) ha_eq
          rw [show oddSupportProd S 1 = d from by dsimp only [d]; rw [alphaDual_some_zero]] at hlt
          obtain ⟨m, hm_eq⟩ := id hqd
          have hqm : ¬ (q : ℤ) ∣ (m : ℤ) := by
            intro hmZ
            have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
            have hq2_2q : q ^ 2 ∣ 2 * q :=
              dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd_2q
            have hq_2 : q ∣ 2 :=
              (Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa [pow_two, mul_comm] using hq2_2q)
            exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2)
          have hm_pos : 0 < m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            rw [hm0', mul_zero] at hm_eq; omega
          have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
          rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by
                rw [hm_eq, Nat.cast_mul]; ring,
              padicValRat.mul (by exact_mod_cast hq.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
              padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
              padicValRat_prime_self' hq,
              show padicValRat q (m : ℚ) = 0 from by
                simpa using padicValRat_int_zero_of_not_dvd' hq hqm,
              padicValRat.pow, padicValRat.one] at hlt
          push_cast at hlt
          omega
        · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
            simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
          have hcurve := (EnDual_equation_iff (q : ℚ) X Y).mp hns.1
          obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_2q (show 2 * q ∣ 4 * q ^ 2 by refine ⟨2 * q, by ring⟩)
          have hdc : (d : ℤ) * (cN : ℤ) = 4 * (q : ℤ) ^ 2 := by exact_mod_cast hcN.symm
          obtain ⟨W, U, V, hcop, heq⟩ :=
            dual_sqClass_int_equation' (n := q) (d := d) (c := cN)
              (by exact_mod_cast hd_pos.ne') hdc
              (oddSupportProd_int_dvd_of_dvd_sq S hS _)
              hX hcurve hr0 ha_eq'
          have hqdZ : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hqd
          have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          obtain ⟨d₀, hd₀⟩ := hqd
          have hq_ndvd_d0 : ¬ q ∣ d₀ := by
            intro hq_d0
            have h1d : q * d₀ ∣ q * 2 := hd₀ ▸ (by simpa [mul_comm] using hd_dvd_2q)
            have h2d : d₀ ∣ 2 := (Nat.mul_dvd_mul_iff_left hq.pos).mp h1d
            exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (dvd_trans hq_d0 h2d))
          have hq_ndvd_d0Z : ¬ (q : ℤ) ∣ (d₀ : ℤ) := fun hd => hq_ndvd_d0 (Int.natCast_dvd.mp hd)
          have hqcZ : (q : ℤ) ∣ (cN : ℤ) := by
            have hdiv : (q : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
              refine ⟨4, ?_⟩
              apply mul_left_cancel₀ hpZ0
              calc (q : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
                    rw [hd₀, Nat.cast_mul]; ring
                _ = 4 * (q : ℤ) ^ 2 := hdc
                _ = (q : ℤ) * ((q : ℤ) * 4) := by ring
            exact (hqZ.dvd_or_dvd hdiv).resolve_left hq_ndvd_d0Z
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hq (by omega)
            (dvd_refl _) (fun hsq => by
              have hsqN : q ^ 2 ∣ q := Int.natCast_dvd.mp hsq
              rw [pow_two] at hsqN
              exact hq.not_dvd_one ((Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa using hsqN)))
            hqdZ hqcZ hdc hcop heq
    · exact alphaDualHom_prime_mem_Q_S_2 hp Q q hq
        (by simp [Finset.mem_insert, Finset.mem_singleton, hq2, hqp])
  have h2 : Nat.card (Set.range (alphaDualHom hpQ0)) ≤ 2 := by
    simpa using card_range_alphaDualHom_pos_le (n := p) hpZ0 {2} hdual_mem
  have hbound : 4 * 2 ^ mwRank p ≤ 8 := by
    calc 4 * 2 ^ mwRank p
        ≤ Nat.card (Set.range (alphaHom hpQ0)) *
          Nat.card (Set.range (alphaDualHom hpQ0)) :=
          two_pow_mwRank_mul_four_le p hpZ0
      _ ≤ 4 * 2 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hpow : 2 ^ mwRank p ≤ 2 := by omega
  by_contra hgt
  have hge2 : 2 ≤ mwRank p := by omega
  have h4 : 4 ≤ 2 ^ mwRank p :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ mwRank p := Nat.pow_le_pow_right (by norm_num) hge2
  omega

/-- For every prime `p ≡ 1 (mod 8)`, `mwRank p ≤ 2`. -/
theorem mwRank_prime_mod_eight_eq_one_le_two
    (p : ℕ) (hp : Nat.Prime p) (h8 : p % 8 = 1) : mwRank p ≤ 2 := by
  have hpZ0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp_ne2 : p ≠ 2 := by omega
  have h1 : Nat.card (Set.range (alphaHom hpQ0)) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := p) hpZ0 {p} (alphaHom_prime_mem_Q_S_2' hp)
  have h2 : Nat.card (Set.range (alphaDualHom hpQ0)) ≤ 4 := by
    have hle := card_range_alphaDualHom_pos_le (n := p) hpZ0 {2, p}
      (alphaDualHom_prime_mem_Q_S_2 hp)
    have hcard : ({2, p} : Finset ℕ).card = 2 := Finset.card_pair hp_ne2.symm
    simpa [hcard] using hle
  have hbound : 4 * 2 ^ mwRank p ≤ 16 := by
    calc 4 * 2 ^ mwRank p
        ≤ Nat.card (Set.range (alphaHom hpQ0)) *
          Nat.card (Set.range (alphaDualHom hpQ0)) :=
          two_pow_mwRank_mul_four_le p hpZ0
      _ ≤ 4 * 4 := Nat.mul_le_mul h1 h2
      _ = 16 := by norm_num
  have hpow : 2 ^ mwRank p ≤ 4 := by omega
  by_contra hgt
  have hge3 : 3 ≤ mwRank p := by omega
  have h8_pow : 8 ≤ 2 ^ mwRank p :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ mwRank p := Nat.pow_le_pow_right (by norm_num) hge3
  omega

private lemma alphaDualHom_two_mul_prime_mod_four_eq_three_apply_zero
    (p : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 3)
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
        rw [h1, hd1]; simp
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
          have h4d : 4 ∣ 2 * p := hq2_2p
          have h2p : 2 ∣ p := by omega
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hpd
          have hp2_2p : p ^ 2 ∣ 2 * p := hqp ▸ hq2_2p
          have hp_2 : p ∣ 2 := by
            rw [pow_two] at hp2_2p
            exact (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hp2_2p)
          exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_2)
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq; omega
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
          have hpdZ : (p : ℤ) ∣ (d : ℤ) := by rw [hd_eq_p]
          have hpcZ : (p : ℤ) ∣ (cN : ℤ) := by rw [hc_eq]; exact ⟨16, by push_cast; ring⟩
          have hp_ndvd_4 : ¬ (p : ℤ) ^ 2 ∣ 2 * (p : ℤ) := by
            intro hsq
            have hsqN : p ^ 2 ∣ 2 * p := Int.natCast_dvd.mp hsq
            rw [pow_two] at hsqN
            have hp2 : p ∣ 2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hsqN)
            exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp h4
            ⟨2, by ring⟩ hp_ndvd_4 hpdZ hpcZ hdc hcop heq

/-- For every prime `p ≡ 3 (mod 4)`, `mwRank (2 * p) ≤ 1`. -/
theorem mwRank_two_mul_prime_mod_four_eq_three_le_one
    (p : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 3) : mwRank (2 * p) ≤ 1 := by
  have hp_ne2 : p ≠ 2 := by omega
  have h2pZ0 : (2 * (p : ℤ)) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have h2pQ0 : ((2 * (p : ℤ) : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hp.pos).ne'
  have hprim_mem : ∀ P : (En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point,
      (alphaHom h2pQ0 P).toMul ∈ Q_S_2 ({2, p} : Finset ℕ) := by
    intro P q hq hqS
    change padicParity q (QuotientGroup.mk _) = 1
    rw [padicParity_mk_eq_one_iff hq]
    rcases P with _ | ⟨x, y, hns⟩
    · rw [show (Affine.Point.zero : (En ((2 * (p : ℤ) : ℤ) : ℚ)).toAffine.Point) = 0 from rfl,
          Units.val_mk0, alpha_zero]; simp
    · by_cases hx : x = 0
      · subst hx; rw [Units.val_mk0, alpha_some_zero]; simp
      · rw [Units.val_mk0, alpha_some_ne_zero hx]
        have hq_ndvd : ¬ (q : ℤ) ∣ (2 * (p : ℤ)) := by
          intro hd
          apply hqS
          have hdN : q ∣ 2 * p := Int.natCast_dvd.mp (by simpa [Nat.cast_mul] using hd)
          rcases hq.dvd_mul.mp hdN with h2d | hpd
          · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hpd]; simp
        exact even_padicValRat_of_En_not_dvd h2pZ0 hq hq_ndvd hx
          ((En_equation_iff ((2 * (p : ℤ) : ℤ) : ℚ) x y).mp hns.1)
  have h1 : Nat.card (Set.range (alphaHom h2pQ0)) ≤ 8 := by
    have hle := card_range_alphaHom_le (n := 2 * (p : ℤ)) h2pZ0 {2, p} hprim_mem
    have hcard : ({2, p} : Finset ℕ).card = 2 := Finset.card_pair hp_ne2.symm
    simpa [hcard] using hle
  have h2 : Nat.card (Set.range (alphaDualHom h2pQ0)) ≤ 1 := by
    let f : Set.range (alphaDualHom h2pQ0) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext
        ((alphaDualHom_two_mul_prime_mod_four_eq_three_apply_zero p hp h4 Q₁).trans
         (alphaDualHom_two_mul_prime_mod_four_eq_three_apply_zero p hp h4 Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank (2 * p) ≤ 8 := by
    calc 4 * 2 ^ mwRank (2 * p)
        ≤ Nat.card (Set.range (alphaHom h2pQ0)) *
          Nat.card (Set.range (alphaDualHom h2pQ0)) :=
          two_pow_mwRank_mul_four_le (2 * p) h2pZ0
      _ ≤ 8 * 1 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hpow : 2 ^ mwRank (2 * p) ≤ 2 := by omega
  by_contra hgt
  have hge2 : 2 ≤ mwRank (2 * p) := by omega
  have h4_pow : 4 ≤ 2 ^ mwRank (2 * p) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ mwRank (2 * p) := Nat.pow_le_pow_right (by norm_num) hge2
  omega

/-- **Universal Odd-Prime Rank Bound**: for every odd prime `p`, `mwRank p ≤ 2`. -/
theorem mwRank_odd_prime_le_two
    (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) : mwRank p ≤ 2 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2
    · exact hodd
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  · exact mwRank_prime_mod_eight_eq_one_le_two p hp h
  · exact (mwRank_prime_mod_eight_eq_three p hp h).le.trans (by norm_num)
  · exact (mwRank_prime_mod_eight_eq_five_le_one p hp h).trans (by norm_num)
  · exact (mwRank_prime_mod_eight_eq_seven_le_one p hp h).trans (by norm_num)

end InfiniteRankOneUpperBounds

end Bsd389a1
