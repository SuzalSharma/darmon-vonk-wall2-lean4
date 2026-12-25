import Bsd389a1.MordellWeilRank
import Mathlib.Data.ZMod.Basic

/-!
# Exact Mordell-Weil Rank 1 for `E_5` and `E_6`

Using the 2-descent bound `two_pow_mwRank_mul_four_le`, lower bounds `mwRank_5_ge_one` and
`mwRank_6_ge_one`, and 2-adic / 3-adic / 5-adic local obstructions on `alphaDualHom`, this file
proves:
- `mwRank_5_eq_one : mwRank 5 = 1`
- `mwRank_6_eq_one : mwRank 6 = 1`

It also exports reusable local 2-descent helpers (`card_range_alphaHom_le`,
`card_range_alphaDualHom_pos_le`, `dual_sqClass_int_equation'`, `no_primitive_sol_mod16`,
`no_primitive_sol_mod9`) for downstream exact-rank proofs.
-/

namespace Bsd389a1

open WeierstrassCurve

section SharedLocalDescentHelpers

lemma padicValRat_prime_self' {p : ℕ} (hp : p.Prime) : padicValRat p (p : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show (p : ℚ) = ((p : ℕ) : ℚ) from rfl, padicValRat.of_nat]
  exact_mod_cast padicValNat.self hp.one_lt

lemma padicValRat_int_zero_of_not_dvd' {p : ℕ} (hp : p.Prime) {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) : padicValRat p (m : ℚ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd hm, Nat.cast_zero]

lemma sqClass_eq_one_of_pos_even' {u : ℚˣ} (hpos : 0 < (u : ℚ))
    (heven : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ))) :
    QuotientGroup.mk u = (1 : SqClass) := by
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hpos.le, heven⟩
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact u.ne_zero hr
  rw [← QuotientGroup.mk_one, quotient_mk_eq_iff_sqEquiv]
  exact ⟨r, hr0, by simpa [sq] using hr⟩

lemma int_dvd_mul_of_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {k : ℤ}
    (h : (p : ℤ) * q ∣ k ^ 2) : (p : ℤ) * q ∣ k := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hp_dvd : (p : ℤ) ∣ k :=
    hpZ.dvd_of_dvd_pow (dvd_trans (dvd_mul_right (p : ℤ) (q : ℤ)) h)
  have hq_dvd : (q : ℤ) ∣ k :=
    hqZ.dvd_of_dvd_pow (dvd_trans (dvd_mul_left (q : ℤ) (p : ℤ)) h)
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr ((Nat.coprime_primes hp hq).mpr hne)
  exact hcop.mul_dvd hp_dvd hq_dvd

theorem alphaDual_pos (n : ℚ) (hn : n ≠ 0) (Q : (EnDual n).toAffine.Point) :
    0 < alphaDual n Q := by
  rcases Q with _ | ⟨X, Y, hns⟩
  · rw [show (Affine.Point.zero : (EnDual n).toAffine.Point) = 0 from rfl, alphaDual_zero]
    exact one_pos
  · by_cases hX : X = 0
    · subst hX; rw [alphaDual_some_zero]; exact one_pos
    · rw [alphaDual_some_ne_zero hX]
      have hcurve := (EnDual_equation_iff n X Y).mp hns.1
      have hpos : 0 < X ^ 2 + 4 * n ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg X) (mul_pos (by norm_num) (sq_pos_of_ne_zero hn))
      have hprod : 0 ≤ X * (X ^ 2 + 4 * n ^ 2) := by
        calc (0 : ℚ) ≤ Y ^ 2 := sq_nonneg Y
          _ = X * (X ^ 2 + 4 * n ^ 2) := by rw [hcurve]; ring
      by_contra hle
      push_neg at hle
      have hlt : X < 0 := lt_of_le_of_ne hle hX
      have := mul_neg_of_neg_of_pos hlt hpos
      linarith

private lemma rat_isInt_of_sq {z : ℚ} {M : ℤ} (hz : z ^ 2 = (M : ℚ)) :
    ∃ Z : ℤ, z = (Z : ℚ) := by
  have hnum : (z.num : ℚ) / (z.den : ℚ) = z := Rat.num_div_den z
  have hden0 : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  have hq : (z.num : ℚ) ^ 2 = (M : ℚ) * (z.den : ℚ) ^ 2 := by
    rw [← hnum, div_pow] at hz
    field_simp [hden0] at hz
    linarith
  have hZ : z.num ^ 2 = M * (z.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvdZ : (z.den : ℤ) ∣ z.num ^ 2 := ⟨M * z.den, by linarith⟩
  have hdvdN : z.den ∣ z.num.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Int.natAbs_sq] using hdvdZ
  have hcop : Nat.Coprime z.den (z.num.natAbs ^ 2) := z.reduced.symm.pow_right 2
  have hden1 : z.den = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (dvd_refl z.den) hdvdN)
  refine ⟨z.num, ?_⟩
  rw [← hnum, hden1]
  simp

theorem dual_sqClass_int_equation' {n d c : ℤ} (hd0 : d ≠ 0) (hdc : d * c = 4 * n ^ 2)
    (hd_dvd : ∀ k : ℤ, d ∣ k ^ 2 → d ∣ k) {X Y : ℚ} (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * (n : ℚ) ^ 2 * X) {r : ℚ} (hr0 : r ≠ 0)
    (ha_eq : X = (d : ℚ) * r ^ 2) :
    ∃ W U V : ℤ, IsCoprime U V ∧ W ^ 2 = d * U ^ 4 + c * V ^ 4 := by
  let p : ℤ := r.num
  let q : ℤ := (r.den : ℤ)
  have hq_pos : 0 < q := Int.natCast_pos.mpr r.pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hp0 : p ≠ 0 := Rat.num_ne_zero.mpr hr0
  have hpQ0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hcop : IsCoprime p q :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [p, q, Int.natAbs_natCast] using r.reduced)
  have hr_eq : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
  let z : ℚ := Y * (q : ℚ) ^ 3 / (p : ℚ)
  have hz_sq : z ^ 2 = ((d ^ 3 * p ^ 4 + 4 * n ^ 2 * d * q ^ 4 : ℤ) : ℚ) := by
    rw [ha_eq, hr_eq] at hcurve
    have hY2 : Y ^ 2 = (d : ℚ) ^ 3 * (p : ℚ) ^ 6 / (q : ℚ) ^ 6 +
        4 * (n : ℚ) ^ 2 * (d : ℚ) * (p : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
      linear_combination hcurve
    dsimp only [z]
    rw [div_pow, mul_pow, hY2]
    field_simp [hpQ0, hq0]
    push_cast
    ring
  obtain ⟨Z, hZ⟩ := rat_isInt_of_sq hz_sq
  have hZ_sq : Z ^ 2 = d ^ 3 * p ^ 4 + 4 * n ^ 2 * d * q ^ 4 := by
    have hz_eq : (Z : ℚ) ^ 2 = ((d ^ 3 * p ^ 4 + 4 * n ^ 2 * d * q ^ 4 : ℤ) : ℚ) := by
      rw [← hZ]; exact hz_sq
    exact_mod_cast hz_eq
  have hd_dvd_sq : d ∣ Z ^ 2 := ⟨d ^ 2 * p ^ 4 + 4 * n ^ 2 * q ^ 4, by linarith⟩
  obtain ⟨W, hW⟩ := hd_dvd Z hd_dvd_sq
  refine ⟨W, p, q, hcop, ?_⟩
  have hmul : d ^ 2 * W ^ 2 = d ^ 2 * (d * p ^ 4 + c * q ^ 4) := by
    calc d ^ 2 * W ^ 2 = Z ^ 2 := by rw [hW]; ring
      _ = d ^ 3 * p ^ 4 + (d * c) * d * q ^ 4 := by rw [hZ_sq, hdc]
      _ = d ^ 2 * (d * p ^ 4 + c * q ^ 4) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hd0) hmul

lemma even_padicValRat_of_En_not_dvd {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ (p : ℤ) ∣ n) {x y : ℚ} (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    Even (padicValRat p x) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hvn : padicValRat p ((n : ℚ) ^ 2) = 0 := by
    rw [padicValRat.pow, padicValRat_int_zero_of_not_dvd' hp hp_ndvd, mul_zero]
  have hvn2 : padicValRat p (-((n : ℚ) ^ 2)) = 0 := by
    rw [padicValRat.neg, hvn]
  by_cases hy : y = 0
  · have hfac : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by
      calc x * (x ^ 2 - (n : ℚ) ^ 2) = x ^ 3 - (n : ℚ) ^ 2 * x := by ring
        _ = y ^ 2 := hcurve.symm
        _ = 0 := by rw [hy]; ring
    rcases mul_eq_zero.mp hfac with rfl | hsq
    · exact absurd rfl hx
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq) with rfl | rfl
      · rw [padicValRat_int_zero_of_not_dvd' hp hp_ndvd]; exact ⟨0, rfl⟩
      · rw [padicValRat.neg, padicValRat_int_zero_of_not_dvd' hp hp_ndvd]; exact ⟨0, rfl⟩
  · have hn2_ne : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hnQ
    have hneg_n2_ne : -((n : ℚ) ^ 2) ≠ 0 := neg_ne_zero.mpr hn2_ne
    rcases lt_trichotomy (padicValRat p x) 0 with hvx_neg | hvx_zero | hvx_pos
    · have hsum_ne : x ^ 3 + -((n : ℚ) ^ 2 * x) ≠ 0 := by
        rw [show x ^ 3 + -((n : ℚ) ^ 2 * x) = y ^ 2 by rw [hcurve]; ring]
        exact pow_ne_zero 2 hy
      have hlt : padicValRat p (x ^ 3) < padicValRat p (-((n : ℚ) ^ 2 * x)) := by
        rw [padicValRat.neg, padicValRat.mul hn2_ne hx, hvn, padicValRat.pow]
        push_cast
        omega
      have hval := padicValRat.add_eq_of_lt hsum_ne (pow_ne_zero 3 hx)
        (neg_ne_zero.mpr (mul_ne_zero hn2_ne hx)) hlt
      have hval_y : padicValRat p (y ^ 2) = 3 * padicValRat p x := by
        rw [show y ^ 2 = x ^ 3 + -((n : ℚ) ^ 2 * x) by rw [hcurve]; ring, hval, padicValRat.pow]
        push_cast; ring
      rw [padicValRat.pow] at hval_y
      push_cast at hval_y
      exact ⟨padicValRat p y - padicValRat p x, by omega⟩
    · rw [hvx_zero]; exact ⟨0, rfl⟩
    · have hsum_ne : -((n : ℚ) ^ 2) + x ^ 2 ≠ 0 := by
        intro h0
        apply pow_ne_zero 2 hy
        rw [hcurve]
        linear_combination x * h0
      have hlt : padicValRat p (-((n : ℚ) ^ 2)) < padicValRat p (x ^ 2) := by
        rw [hvn2, padicValRat.pow]
        push_cast
        omega
      have hval_sum : padicValRat p (x ^ 2 - (n : ℚ) ^ 2) = 0 := by
        rw [show x ^ 2 - (n : ℚ) ^ 2 = -((n : ℚ) ^ 2) + x ^ 2 by ring,
            padicValRat.add_eq_of_lt hsum_ne hneg_n2_ne (pow_ne_zero 2 hx) hlt, hvn2]
      have hsum_ne' : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by rwa [show x ^ 2 - (n : ℚ) ^ 2 = -((n : ℚ) ^ 2) + x ^ 2 by ring]
      have hval_y : padicValRat p (y ^ 2) = padicValRat p x := by
        calc padicValRat p (y ^ 2) = padicValRat p (x * (x ^ 2 - (n : ℚ) ^ 2)) := by
              rw [hcurve]; ring_nf
          _ = padicValRat p x + padicValRat p (x ^ 2 - (n : ℚ) ^ 2) := padicValRat.mul hx hsum_ne'
          _ = padicValRat p x := by rw [hval_sum, add_zero]
      rw [padicValRat.pow] at hval_y
      push_cast at hval_y
      exact ⟨padicValRat p y, by omega⟩

theorem card_range_alphaHom_le {n : ℤ} (hn : n ≠ 0) (T : Finset ℕ)
    (hmem : ∀ P : (En (n : ℚ)).toAffine.Point,
      (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) P).toMul ∈ Q_S_2 T) :
    Nat.card (Set.range (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) ≤ 2 * 2 ^ T.card := by
  let hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let u : Set.range (alphaHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  let f : Set.range (alphaHom hnQ) → Bool × (T → Multiplicative (ZMod 2)) :=
    fun y => (decide (0 < ((u y : ℚ))), fun p => padicParity p.1 (QuotientGroup.mk (u y)))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hsgn : decide (0 < ((u y₁ : ℚ))) = decide (0 < ((u y₂ : ℚ))) := congrArg Prod.fst h
    have hpar : ∀ p : T, padicParity p.1 (QuotientGroup.mk (u y₁)) =
        padicParity p.1 (QuotientGroup.mk (u y₂)) := fun p => congrFun (congrArg Prod.snd h) p
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      by_cases h1 : 0 < (u y₁ : ℚ)
      · have h2 : 0 < (u y₂ : ℚ) := by
          have hs' := hsgn
          simp [h1] at hs'
          exact hs'
        exact mul_pos (inv_pos.mpr h1) h2
      · have h1' : (u y₁ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h1) (u y₁).ne_zero
        have h2 : ¬ 0 < (u y₂ : ℚ) := by
          have hs' := hsgn
          simp [h1] at hs'
          exact not_lt.mpr hs'
        have h2' : (u y₂ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp h2) (u y₂).ne_zero
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1') h2'
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      have hmul : padicParity p (QuotientGroup.mk v) =
          (padicParity p (QuotientGroup.mk (u y₁)))⁻¹ * padicParity p (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            map_mul, map_inv]
      rw [hmul]
      by_cases hpT : p ∈ T
      · rw [hpar ⟨p, hpT⟩, inv_mul_cancel]
      · obtain ⟨P₁, hP₁⟩ := y₁.2
        obtain ⟨P₂, hP₂⟩ := y₂.2
        have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 T := by
          rw [hu y₁, ← hP₁]; exact hmem P₁
        have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 T := by
          rw [hu y₂, ← hP₂]; exact hmem P₂
        rw [hq₁ p hp hpT, hq₂ p hp hpT, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact (inv_mul_eq_one.mp hv1)
    apply Subtype.ext
    apply Additive.toMul.injective
    rw [← hu y₁, ← hu y₂, heq]
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcard : Nat.card (Bool × (T → Multiplicative (ZMod 2))) = 2 * 2 ^ T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_coe, hcardM]
  exact hle.trans_eq hcard

theorem card_range_alphaDualHom_pos_le {n : ℤ} (hn : n ≠ 0) (T : Finset ℕ)
    (hmem : ∀ Q : (EnDual (n : ℚ)).toAffine.Point,
      (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 T) :
    Nat.card (Set.range (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) ≤ 2 ^ T.card := by
  let hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let u : Set.range (alphaDualHom hnQ) → ℚˣ :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose
  have hu : ∀ y, QuotientGroup.mk (u y) = y.1.toMul :=
    fun y => (QuotientGroup.mk_surjective y.1.toMul).choose_spec
  have hu_pos : ∀ y, 0 < (u y : ℚ) := by
    intro y
    obtain ⟨Q, hQ⟩ := y.2
    have hmk : (QuotientGroup.mk (u y) : SqClass) =
        QuotientGroup.mk (Units.mk0 (alphaDual (n : ℚ) Q) (alphaDual_ne_zero (n : ℚ) Q)) := by
      rw [hu y, ← hQ]
      rfl
    obtain ⟨c, hc, hcu⟩ := quotient_mk_eq_iff_sqEquiv.mp hmk
    rw [Units.val_mk0] at hcu
    rw [hcu]
    exact mul_pos (alphaDual_pos (n : ℚ) hnQ Q) (sq_pos_of_ne_zero hc)
  let f : Set.range (alphaDualHom hnQ) → (T → Multiplicative (ZMod 2)) :=
    fun y p => padicParity p.1 (QuotientGroup.mk (u y))
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    have hpar : ∀ p : T, padicParity p.1 (QuotientGroup.mk (u y₁)) =
        padicParity p.1 (QuotientGroup.mk (u y₂)) := fun p => congrFun h p
    let v : ℚˣ := (u y₁)⁻¹ * u y₂
    have hv_pos : 0 < (v : ℚ) := by
      rw [show (v : ℚ) = (u y₁ : ℚ)⁻¹ * (u y₂ : ℚ) by simp [v]]
      exact mul_pos (inv_pos.mpr (hu_pos y₁)) (hu_pos y₂)
    have hv_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (v : ℚ)) := by
      intro p hp
      rw [← padicParity_mk_eq_one_iff hp]
      have hmul : padicParity p (QuotientGroup.mk v) =
          (padicParity p (QuotientGroup.mk (u y₁)))⁻¹ * padicParity p (QuotientGroup.mk (u y₂)) := by
        rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            map_mul, map_inv]
      rw [hmul]
      by_cases hpT : p ∈ T
      · rw [hpar ⟨p, hpT⟩, inv_mul_cancel]
      · obtain ⟨Q₁, hQ₁⟩ := y₁.2
        obtain ⟨Q₂, hQ₂⟩ := y₂.2
        have hq₁ : QuotientGroup.mk (u y₁) ∈ Q_S_2 T := by
          rw [hu y₁, ← hQ₁]; exact hmem Q₁
        have hq₂ : QuotientGroup.mk (u y₂) ∈ Q_S_2 T := by
          rw [hu y₂, ← hQ₂]; exact hmem Q₂
        rw [hq₁ p hp hpT, hq₂ p hp hpT, inv_one, one_mul]
    have hv1 : QuotientGroup.mk v = (1 : SqClass) := sqClass_eq_one_of_pos_even' hv_pos hv_even
    have heq : (QuotientGroup.mk (u y₁) : SqClass) = QuotientGroup.mk (u y₂) := by
      rw [show v = (u y₁)⁻¹ * u y₂ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hv1
      exact inv_mul_eq_one.mp hv1
    apply Subtype.ext
    apply Additive.toMul.injective
    rw [← hu y₁, ← hu y₂, heq]
  have hle := Nat.card_le_card_of_injective f hf
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  have hcard : Nat.card (T → Multiplicative (ZMod 2)) = 2 ^ T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hcardM]
  exact hle.trans_eq hcard

theorem no_primitive_sol_mod16 {d c W U V : ℤ} (hd : d % 4 = 2) (hc : c % 16 = 8)
    (hcop : IsCoprime U V) (heq : W ^ 2 = d * U ^ 4 + c * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain ⟨d₁, rfl⟩ : ∃ d₁, d = 2 * d₁ := ⟨d / 2, by omega⟩
  have hd1_ndvd : ¬ (2 : ℤ) ∣ d₁ := by omega
  obtain ⟨c₁, rfl⟩ : ∃ c₁, c = 8 * c₁ := ⟨c / 8, by omega⟩
  have hc1_ndvd : ¬ (2 : ℤ) ∣ c₁ := by omega
  have hW2 : (2 : ℤ) ∣ W ^ 2 := ⟨d₁ * U ^ 4 + 4 * c₁ * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ : (2 : ℤ) ∣ W := hp2Z.dvd_of_dvd_pow hW2
  have heq1 : 2 * W₁ ^ 2 = d₁ * U ^ 4 + 4 * c₁ * V ^ 4 := by linarith
  have hU4_dvd : (2 : ℤ) ∣ U ^ 4 := by
    have hdvd : (2 : ℤ) ∣ d₁ * U ^ 4 := ⟨W₁ ^ 2 - 2 * c₁ * V ^ 4, by linarith⟩
    rcases hp2Z.dvd_or_dvd hdvd with h2d | h2U4
    · exact absurd h2d hd1_ndvd
    · exact h2U4
  obtain ⟨U₁, rfl⟩ : (2 : ℤ) ∣ U := hp2Z.dvd_of_dvd_pow hU4_dvd
  have heq2 : W₁ ^ 2 = 8 * d₁ * U₁ ^ 4 + 2 * c₁ * V ^ 4 := by linarith
  have hW1_2 : (2 : ℤ) ∣ W₁ ^ 2 := ⟨4 * d₁ * U₁ ^ 4 + c₁ * V ^ 4, by linarith⟩
  obtain ⟨W₂, rfl⟩ : (2 : ℤ) ∣ W₁ := hp2Z.dvd_of_dvd_pow hW1_2
  have heq3 : 2 * W₂ ^ 2 = 4 * d₁ * U₁ ^ 4 + c₁ * V ^ 4 := by linarith
  have hV4_dvd : (2 : ℤ) ∣ V ^ 4 := by
    have hdvd : (2 : ℤ) ∣ c₁ * V ^ 4 := ⟨W₂ ^ 2 - 2 * d₁ * U₁ ^ 4, by linarith⟩
    rcases hp2Z.dvd_or_dvd hdvd with h2c | h2V4
    · exact absurd h2c hc1_ndvd
    · exact h2V4
  obtain ⟨V₁, rfl⟩ : (2 : ℤ) ∣ V := hp2Z.dvd_of_dvd_pow hV4_dvd
  have hunit : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' ⟨U₁, by ring⟩ ⟨V₁, by ring⟩
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

theorem no_primitive_sol_mod9 {d c W U V : ℤ}
    (hdc : (d % 9 = 3 ∧ c % 9 = 3) ∨ (d % 9 = 6 ∧ c % 9 = 6))
    (hcop : IsCoprime U V) (heq : W ^ 2 = d * U ^ 4 + c * V ^ 4) : False := by
  have hp3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  rcases hdc with ⟨hd3, hc3⟩ | ⟨hd6, hc6⟩
  · obtain ⟨d₁, rfl⟩ : ∃ d₁, d = 3 * d₁ := ⟨d / 3, by omega⟩
    obtain ⟨c₁, rfl⟩ : ∃ c₁, c = 3 * c₁ := ⟨c / 3, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, d₁ = 3 * k + 1 := ⟨(d₁ - 1) / 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, c₁ = 3 * m + 1 := ⟨(c₁ - 1) / 3, by omega⟩
    have hW3 : (3 : ℤ) ∣ W ^ 2 := ⟨(3 * k + 1) * U ^ 4 + (3 * m + 1) * V ^ 4, by linarith⟩
    obtain ⟨W₁, rfl⟩ := hp3Z.dvd_of_dvd_pow hW3
    have heq1 : 3 * W₁ ^ 2 = (3 * k + 1) * U ^ 4 + (3 * m + 1) * V ^ 4 := by linarith
    have hz := congrArg (Int.cast : ℤ → ZMod 3) heq1
    push_cast at hz
    have h30 : (3 : ZMod 3) = 0 := by decide
    simp only [h30, zero_mul, zero_add, one_mul] at hz
    have hUV0 : (U : ZMod 3) = 0 ∧ (V : ZMod 3) = 0 :=
      (by decide : ∀ u v : ZMod 3, u ^ 4 + v ^ 4 = 0 → u = 0 ∧ v = 0) _ _ hz.symm
    have h3U : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hUV0.1
    have h3V : (3 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 3).mp hUV0.2
    have hunit : IsUnit (3 : ℤ) := hcop.isUnit_of_dvd' h3U h3V
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  · obtain ⟨d₁, rfl⟩ : ∃ d₁, d = 3 * d₁ := ⟨d / 3, by omega⟩
    obtain ⟨c₁, rfl⟩ : ∃ c₁, c = 3 * c₁ := ⟨c / 3, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, d₁ = 3 * k + 2 := ⟨(d₁ - 2) / 3, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, c₁ = 3 * m + 2 := ⟨(c₁ - 2) / 3, by omega⟩
    have hW3 : (3 : ℤ) ∣ W ^ 2 := ⟨(3 * k + 2) * U ^ 4 + (3 * m + 2) * V ^ 4, by linarith⟩
    obtain ⟨W₁, rfl⟩ := hp3Z.dvd_of_dvd_pow hW3
    have heq1 : 3 * W₁ ^ 2 = (3 * k + 2) * U ^ 4 + (3 * m + 2) * V ^ 4 := by linarith
    have hz := congrArg (Int.cast : ℤ → ZMod 3) heq1
    push_cast at hz
    have h30 : (3 : ZMod 3) = 0 := by decide
    simp only [h30, zero_mul, zero_add] at hz
    have hUV0 : (U : ZMod 3) = 0 ∧ (V : ZMod 3) = 0 :=
      (by decide : ∀ u v : ZMod 3, 2 * u ^ 4 + 2 * v ^ 4 = 0 → u = 0 ∧ v = 0) _ _ hz.symm
    have h3U : (3 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 3).mp hUV0.1
    have h3V : (3 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 3).mp hUV0.2
    have hunit : IsUnit (3 : ℤ) := hcop.isUnit_of_dvd' h3U h3V
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

end SharedLocalDescentHelpers

section RankOneE5

private lemma no_primitive_sol_n5_d2 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 2 * U ^ 4 + 50 * V ^ 4) : False := by
  have hp2Z : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hW2 : (2 : ℤ) ∣ W ^ 2 := ⟨U ^ 4 + 25 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp2Z.dvd_of_dvd_pow hW2
  have heq1 : 2 * W₁ ^ 2 = U ^ 4 + 25 * V ^ 4 := by linarith
  have hU_ndvd : ¬ (2 : ℤ) ∣ U := by
    intro ⟨u, hu⟩
    have hV4 : (2 : ℤ) ∣ 25 * V ^ 4 := ⟨W₁ ^ 2 - 8 * u ^ 4, by rw [hu] at heq1; linarith⟩
    have hV2 : (2 : ℤ) ∣ V := by
      rcases hp2Z.dvd_or_dvd hV4 with h25 | hV4'
      · omega
      · exact hp2Z.dvd_of_dvd_pow hV4'
    have hunit : IsUnit (2 : ℤ) := hcop.isUnit_of_dvd' ⟨u, hu⟩ hV2
    rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h
  have hV_ndvd : ¬ (2 : ℤ) ∣ V := by
    intro ⟨v, hv⟩
    have hU4 : (2 : ℤ) ∣ U ^ 4 := ⟨W₁ ^ 2 - 200 * v ^ 4, by rw [hv] at heq1; linarith⟩
    exact hU_ndvd (hp2Z.dvd_of_dvd_pow hU4)
  obtain ⟨k, rfl⟩ : ∃ k, U = 2 * k + 1 := ⟨(U - 1) / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, V = 2 * m + 1 := ⟨(V - 1) / 2, by omega⟩
  have hz := congrArg (Int.cast : ℤ → ZMod 16) heq1
  push_cast at hz
  have hpow4 : ∀ x : ZMod 16, (2 * x + 1) ^ 4 = 1 := by decide
  rw [hpow4 (k : ZMod 16), hpow4 (m : ZMod 16)] at hz
  exact (by decide : ∀ w : ZMod 16, 2 * w ^ 2 = 1 + 25 * 1 → False) _ hz

private lemma no_primitive_sol_n5_d10 {W U V : ℤ} (hcop : IsCoprime U V)
    (heq : W ^ 2 = 10 * U ^ 4 + 10 * V ^ 4) : False := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp5Z : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp hp5
  have h5W : (5 : ℤ) ∣ W ^ 2 := ⟨2 * U ^ 4 + 2 * V ^ 4, by linarith⟩
  obtain ⟨W₁, rfl⟩ := hp5Z.dvd_of_dvd_pow h5W
  have heq1 : 5 * W₁ ^ 2 = 2 * U ^ 4 + 2 * V ^ 4 := by linarith
  have hz := congrArg (Int.cast : ℤ → ZMod 5) heq1
  push_cast at hz
  have h50 : (5 : ZMod 5) = 0 := by decide
  simp only [h50, zero_mul] at hz
  have hUV : (U : ZMod 5) = 0 ∧ (V : ZMod 5) = 0 :=
    (by decide : ∀ u v : ZMod 5, 0 = 2 * u ^ 4 + 2 * v ^ 4 → u = 0 ∧ v = 0) _ _ hz
  have h5U : (5 : ℤ) ∣ U := (ZMod.intCast_zmod_eq_zero_iff_dvd U 5).mp hUV.1
  have h5V : (5 : ℤ) ∣ V := (ZMod.intCast_zmod_eq_zero_iff_dvd V 5).mp hUV.2
  have hunit : IsUnit (5 : ℤ) := hcop.isUnit_of_dvd' h5U h5V
  rcases Int.isUnit_iff.mp hunit with h | h <;> norm_num at h

private lemma alphaHom_5_mem_Q_S_2 (P : (En (5 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (5 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 {5} := by
  intro p hp hp5
  rw [Finset.mem_singleton] at hp5
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (5 : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alpha_zero]
    simp
  · by_cases hx : x = 0
    · subst hx
      rw [Units.val_mk0, alpha_some_zero]
      simp
    · rw [Units.val_mk0, alpha_some_ne_zero hx]
      have hp_ndvd : ¬ (p : ℤ) ∣ 5 := by
        intro hd
        have hdN : p ∣ 5 := Int.natCast_dvd.mp hd
        have hp5_prime : Nat.Prime 5 := by norm_num
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hp hp5_prime).mp hdN)
      exact even_padicValRat_of_En_not_dvd (by norm_num) hp hp_ndvd hx
        ((En_equation_iff 5 x y).mp hns.1)

private lemma alphaDual_5_even_two (Q : (EnDual (5 : ℚ)).toAffine.Point) :
    Even (padicValRat 2 (alphaDual 5 Q)) := by
  by_contra h2
  have hp5 : Nat.Prime 5 := by norm_num
  have hv2_self : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' Nat.prime_two
  have hv5_self : padicValRat 5 (5 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' hp5
  have hpos : 0 < alphaDual 5 Q := alphaDual_pos 5 (by norm_num) Q
  have heven_other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      Even (padicValRat p (alphaDual 5 Q)) := by
    intro p hp hp2 hp5ne
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 5 := by
      intro hd
      have hdN : p ∣ 2 * 5 := Int.natCast_dvd.mp hd
      rcases hp.dvd_mul.mp hdN with h2d | h5d
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
      · exact hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp h5d)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (5 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero]; simp
      · rw [alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 5 X Y).mp hns.1)
  let u : ℚˣ := Units.mk0 ((2 : ℚ)⁻¹ * alphaDual 5 Q)
    (mul_ne_zero (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 5 Q))
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr two_pos) hpos
  have hu_even_not5 : ∀ p : ℕ, p.Prime → p ≠ 5 → Even (padicValRat p (u : ℚ)) := by
    intro p hp hp5ne
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((2 : ℚ)⁻¹ * alphaDual 5 Q))
    rw [padicValRat.mul (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 5 Q), padicValRat.inv]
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
      exact heven_other p hp hp2 hp5ne
  by_cases h5 : Even (padicValRat 5 (u : ℚ))
  · have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := fun p hp => by
      by_cases hp5ne : p = 5
      · subst hp5ne; exact h5
      · exact hu_even_not5 p hp hp5ne
    obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
    have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
    have ha_eq : alphaDual 5 Q = 2 * r ^ 2 := by
      have hu_eq : (2 : ℚ)⁻¹ * alphaDual 5 Q = r * r := hr
      linarith
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (5 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 5) (d := 2) (c := 50)
            (by norm_num) (by norm_num) (fun k hk => Int.Prime.dvd_pow' Nat.prime_two hk)
            hX ((EnDual_equation_iff 5 X Y).mp hns.1) hr0 ha_eq
        exact no_primitive_sol_n5_d2 hcop heq
  · let w : ℚˣ := Units.mk0 ((5 : ℚ)⁻¹ * (u : ℚ))
      (mul_ne_zero (inv_ne_zero (by norm_num)) u.ne_zero)
    have hw_pos : 0 < (w : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hu_pos
    have hw_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (w : ℚ)) := by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      change Even (padicValRat p ((5 : ℚ)⁻¹ * (u : ℚ)))
      rw [padicValRat.mul (inv_ne_zero (by norm_num)) u.ne_zero, padicValRat.inv]
      by_cases hp5ne : p = 5
      · subst hp5ne
        rw [hv5_self]
        rw [Int.not_even_iff_odd] at h5
        obtain ⟨k, hk⟩ := h5
        exact ⟨k, by omega⟩
      · have hv5 : padicValRat p (5 : ℚ) = 0 :=
          padicValRat_int_zero_of_not_dvd' hp fun hd =>
            hp5ne ((Nat.prime_dvd_prime_iff_eq hp hp5).mp (Int.natCast_dvd.mp hd))
        rw [hv5, neg_zero, zero_add]
        exact hu_even_not5 p hp hp5ne
    obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hw_pos.le, hw_all⟩
    have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact w.ne_zero hr
    have ha_eq : alphaDual 5 Q = 10 * r ^ 2 := by
      have hw_eq : (5 : ℚ)⁻¹ * ((2 : ℚ)⁻¹ * alphaDual 5 Q) = r * r := hr
      linarith
    have hnot10 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 10 * r0 ^ 2 → False := by
      intro r0 hr0_ne heq_1
      have hlt := congrArg (padicValRat 5) heq_1.symm
      have : Fact (Nat.Prime 5) := ⟨hp5⟩
      have hv5_2 : padicValRat 5 (2 : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hp5 (m := 2) (by decide)
      rw [show (10 : ℚ) * r0 ^ 2 = 5 * (2 * r0 ^ 2) by ring,
          padicValRat.mul (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr0_ne)),
          padicValRat.mul two_ne_zero (pow_ne_zero 2 hr0_ne),
          hv5_self, hv5_2, padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt
      omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (5 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot10 r hr0 ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq
        exact hnot10 r hr0 ha_eq
      · rw [alphaDual_some_ne_zero hX] at ha_eq
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 5) (d := 10) (c := 10)
            (by norm_num) (by norm_num)
            (fun k hk => int_dvd_mul_of_sq Nat.prime_two hp5 (by norm_num) hk)
            hX ((EnDual_equation_iff 5 X Y).mp hns.1) hr0 ha_eq
        exact no_primitive_sol_n5_d10 hcop heq

private lemma alphaDualHom_5_mem_Q_S_2 (Q : (EnDual (5 : ℚ)).toAffine.Point) :
    (alphaDualHom (by norm_num : (5 : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 {5} := by
  intro p hp hp5
  rw [Finset.mem_singleton] at hp5
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  by_cases hp2 : p = 2
  · subst hp2; exact alphaDual_5_even_two Q
  · have hp5_prime : Nat.Prime 5 := by norm_num
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 5 := by
      intro hd
      rcases hp.dvd_mul.mp (Int.natCast_dvd.mp hd) with h2 | h5
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp hp5_prime).mp h5)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (5 : ℚ)).toAffine.Point) = 0 from rfl,
          Units.val_mk0, alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [Units.val_mk0, alphaDual_some_zero]; simp
      · rw [Units.val_mk0, alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 5 X Y).mp hns.1)

/-- Exact Mordell-Weil rank of `E_5 : y^2 = x^3 - 25 x` is `1`. -/
theorem mwRank_5_eq_one : mwRank 5 = 1 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (5 : ℚ) ≠ 0))) ≤ 4 := by
    simpa using card_range_alphaHom_le (n := 5) (by norm_num) {5} alphaHom_5_mem_Q_S_2
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (5 : ℚ) ≠ 0))) ≤ 2 := by
    simpa using card_range_alphaDualHom_pos_le (n := 5) (by norm_num) {5} alphaDualHom_5_mem_Q_S_2
  have hbound : 4 * 2 ^ mwRank 5 ≤ 8 := by
    calc 4 * 2 ^ mwRank 5
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (5 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (5 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 5 (by norm_num)
      _ ≤ 4 * 2 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hpow : 2 ^ mwRank 5 ≤ 2 := by omega
  have hle : mwRank 5 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ mwRank 5 := by omega
    have h4 : 4 ≤ 2 ^ mwRank 5 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ mwRank 5 := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  exact Nat.le_antisymm hle mwRank_5_ge_one

end RankOneE5

section RankOneE6

private lemma alphaHom_6_mem_Q_S_2 (P : (En (6 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (6 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 ({2, 3} : Finset ℕ) := by
  have hmem := alphaHom_mem_Q_S_2 (n := 6) (by norm_num) P
  intro p hp hpT
  apply hmem p hp
  intro hpS
  rw [supportPrimes, Nat.mem_primeFactors] at hpS
  have hdvd : p ∣ 2 ^ 2 * 3 := by simpa using hpS.2.1
  rcases hp.dvd_mul.mp hdvd with h2p | h3p
  · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)
    exact hpT (by subst hp2; simp)
  · have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3p
    exact hpT (by subst hp3; simp)

private lemma alphaDualHom_6_eq_zero (Q : (EnDual (6 : ℚ)).toAffine.Point) :
    alphaDualHom (by norm_num : (6 : ℚ) ≠ 0) Q = 0 := by
  have hv2_self : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' Nat.prime_two
  have hv3_self : padicValRat 3 (3 : ℚ) = 1 := by
    simpa using padicValRat_prime_self' Nat.prime_three
  have hnot3 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 3 * r0 ^ 2 → False := by
    intro r0 hr0_ne heq_1
    have hlt := congrArg (padicValRat 3) heq_1.symm
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hr0_ne),
        hv3_self, padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt
    omega
  have hnot6 : ∀ r0 : ℚ, r0 ≠ 0 → 1 = 6 * r0 ^ 2 → False := by
    intro r0 hr0_ne heq_1
    have hlt := congrArg (padicValRat 3) heq_1.symm
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv3_2 : padicValRat 3 (2 : ℚ) = 0 := by
      simpa using padicValRat_int_zero_of_not_dvd' Nat.prime_three (m := 2) (by decide)
    rw [show (6 : ℚ) * r0 ^ 2 = 3 * (2 * r0 ^ 2) by ring,
        padicValRat.mul (by norm_num) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr0_ne)),
        padicValRat.mul two_ne_zero (pow_ne_zero 2 hr0_ne),
        hv3_self, hv3_2, padicValRat.pow, padicValRat.one] at hlt
    push_cast at hlt
    omega
  have hpos : 0 < alphaDual 6 Q := alphaDual_pos 6 (by norm_num) Q
  have heven_other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
      Even (padicValRat p (alphaDual 6 Q)) := by
    intro p hp hp2 hp3
    have hp_ndvd : ¬ (p : ℤ) ∣ 2 * 6 := by
      intro hd
      have hdN : p ∣ 2 ^ 2 * 3 := by simpa using Int.natCast_dvd.mp hd
      rcases hp.dvd_mul.mp hdN with h2d | h3d
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d))
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (6 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero]
      simp
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero]; simp
      · rw [alphaDual_some_ne_zero hX]
        exact even_padicValRat_of_dual_curve (by norm_num) hp hp_ndvd hX
          ((EnDual_equation_iff 6 X Y).mp hns.1)
  by_cases h2 : Even (padicValRat 2 (alphaDual 6 Q))
  · by_cases h3 : Even (padicValRat 3 (alphaDual 6 Q))
    · have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p (alphaDual 6 Q)) := fun p hp => by
        by_cases hp2 : p = 2
        · subst hp2; exact h2
        · by_cases hp3 : p = 3
          · subst hp3; exact h3
          · exact heven_other p hp hp2 hp3
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual 6 Q) _)) = 0
      rw [sqClass_eq_one_of_pos_even' hpos (by simpa using hall)]
      rfl
    · exfalso
      let u : ℚˣ := Units.mk0 ((3 : ℚ)⁻¹ * alphaDual 6 Q)
        (mul_ne_zero (inv_ne_zero (by norm_num)) (alphaDual_ne_zero 6 Q))
      have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hpos
      have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
        intro p hp
        have : Fact p.Prime := ⟨hp⟩
        change Even (padicValRat p ((3 : ℚ)⁻¹ * alphaDual 6 Q))
        rw [padicValRat.mul (inv_ne_zero (by norm_num)) (alphaDual_ne_zero 6 Q), padicValRat.inv]
        by_cases hp3 : p = 3
        · subst hp3
          rw [hv3_self]
          rw [Int.not_even_iff_odd] at h3
          obtain ⟨k, hk⟩ := h3
          exact ⟨k, by omega⟩
        · have hv3 : padicValRat p (3 : ℚ) = 0 :=
            padicValRat_int_zero_of_not_dvd' hp fun hd =>
              hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Int.natCast_dvd.mp hd))
          rw [hv3, neg_zero, zero_add]
          by_cases hp2 : p = 2
          · subst hp2; exact h2
          · exact heven_other p hp hp2 hp3
      obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
      have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
      have ha_eq : alphaDual 6 Q = 3 * r ^ 2 := by
        have hu_eq : (3 : ℚ)⁻¹ * alphaDual 6 Q = r * r := hr
        linarith
      rcases Q with _ | ⟨X, Y, hns⟩
      · rw [show (Affine.Point.zero : (EnDual (6 : ℚ)).toAffine.Point) = 0 from rfl,
            alphaDual_zero] at ha_eq
        exact hnot3 r hr0 ha_eq
      · by_cases hX : X = 0
        · subst hX; rw [alphaDual_some_zero] at ha_eq
          exact hnot3 r hr0 ha_eq
        · rw [alphaDual_some_ne_zero hX] at ha_eq
          obtain ⟨W, U, V, hcop, heq⟩ :=
            dual_sqClass_int_equation' (n := 6) (d := 3) (c := 48)
              (by norm_num) (by norm_num) (fun k hk => Int.Prime.dvd_pow' Nat.prime_three hk)
              hX ((EnDual_equation_iff 6 X Y).mp hns.1) hr0 ha_eq
          exact no_primitive_sol_mod9 (Or.inl ⟨rfl, rfl⟩) hcop heq
  · exfalso
    let u : ℚˣ := Units.mk0 ((2 : ℚ)⁻¹ * alphaDual 6 Q)
      (mul_ne_zero (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 6 Q))
    have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr two_pos) hpos
    have hu_even_not3 : ∀ p : ℕ, p.Prime → p ≠ 3 → Even (padicValRat p (u : ℚ)) := by
      intro p hp hp3
      have : Fact p.Prime := ⟨hp⟩
      change Even (padicValRat p ((2 : ℚ)⁻¹ * alphaDual 6 Q))
      rw [padicValRat.mul (inv_ne_zero two_ne_zero) (alphaDual_ne_zero 6 Q), padicValRat.inv]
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
        exact heven_other p hp hp2 hp3
    by_cases h3 : Even (padicValRat 3 (u : ℚ))
    · have hu_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := fun p hp => by
        by_cases hp3 : p = 3
        · subst hp3; exact h3
        · exact hu_even_not3 p hp hp3
      obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_all⟩
      have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
      have ha_eq : alphaDual 6 Q = 2 * r ^ 2 := by
        have hu_eq : (2 : ℚ)⁻¹ * alphaDual 6 Q = r * r := hr
        linarith
      rcases Q with _ | ⟨X, Y, hns⟩
      · rw [show (Affine.Point.zero : (EnDual (6 : ℚ)).toAffine.Point) = 0 from rfl,
            alphaDual_zero] at ha_eq
        exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
      · by_cases hX : X = 0
        · subst hX; rw [alphaDual_some_zero] at ha_eq
          exact not_sqEquiv_two_one ⟨r⁻¹, inv_ne_zero hr0, by field_simp [hr0]; linarith⟩
        · rw [alphaDual_some_ne_zero hX] at ha_eq
          obtain ⟨W, U, V, hcop, heq⟩ :=
            dual_sqClass_int_equation' (n := 6) (d := 2) (c := 72)
              (by norm_num) (by norm_num) (fun k hk => Int.Prime.dvd_pow' Nat.prime_two hk)
              hX ((EnDual_equation_iff 6 X Y).mp hns.1) hr0 ha_eq
          exact no_primitive_sol_mod16 rfl rfl hcop heq
    · let w : ℚˣ := Units.mk0 ((3 : ℚ)⁻¹ * (u : ℚ))
        (mul_ne_zero (inv_ne_zero (by norm_num)) u.ne_zero)
      have hw_pos : 0 < (w : ℚ) := mul_pos (inv_pos.mpr (by norm_num)) hu_pos
      have hw_all : ∀ p : ℕ, p.Prime → Even (padicValRat p (w : ℚ)) := by
        intro p hp
        have : Fact p.Prime := ⟨hp⟩
        change Even (padicValRat p ((3 : ℚ)⁻¹ * (u : ℚ)))
        rw [padicValRat.mul (inv_ne_zero (by norm_num)) u.ne_zero, padicValRat.inv]
        by_cases hp3 : p = 3
        · subst hp3
          rw [hv3_self]
          rw [Int.not_even_iff_odd] at h3
          obtain ⟨k, hk⟩ := h3
          exact ⟨k, by omega⟩
        · have hv3 : padicValRat p (3 : ℚ) = 0 :=
            padicValRat_int_zero_of_not_dvd' hp fun hd =>
              hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Int.natCast_dvd.mp hd))
          rw [hv3, neg_zero, zero_add]
          exact hu_even_not3 p hp hp3
      obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hw_pos.le, hw_all⟩
      have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact w.ne_zero hr
      have ha_eq : alphaDual 6 Q = 6 * r ^ 2 := by
        have hw_eq : (3 : ℚ)⁻¹ * ((2 : ℚ)⁻¹ * alphaDual 6 Q) = r * r := hr
        linarith
      rcases Q with _ | ⟨X, Y, hns⟩
      · rw [show (Affine.Point.zero : (EnDual (6 : ℚ)).toAffine.Point) = 0 from rfl,
            alphaDual_zero] at ha_eq
        exact hnot6 r hr0 ha_eq
      · by_cases hX : X = 0
        · subst hX; rw [alphaDual_some_zero] at ha_eq
          exact hnot6 r hr0 ha_eq
        · rw [alphaDual_some_ne_zero hX] at ha_eq
          obtain ⟨W, U, V, hcop, heq⟩ :=
            dual_sqClass_int_equation' (n := 6) (d := 6) (c := 24)
              (by norm_num) (by norm_num)
              (fun k hk => int_dvd_mul_of_sq Nat.prime_two Nat.prime_three (by norm_num) hk)
              hX ((EnDual_equation_iff 6 X Y).mp hns.1) hr0 ha_eq
          exact no_primitive_sol_mod9 (Or.inr ⟨rfl, rfl⟩) hcop heq

/-- Exact Mordell-Weil rank of `E_6 : y^2 = x^3 - 36 x` is `1`. -/
theorem mwRank_6_eq_one : mwRank 6 = 1 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (6 : ℚ) ≠ 0))) ≤ 8 := by
    have hcard : ({2, 3} : Finset ℕ).card = 2 := by decide
    have hle := card_range_alphaHom_le (n := 6) (by norm_num) {2, 3} alphaHom_6_mem_Q_S_2
    rw [hcard] at hle
    exact hle
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (6 : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom (by norm_num : (6 : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext ((alphaDualHom_6_eq_zero Q₁).trans (alphaDualHom_6_eq_zero Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank 6 ≤ 8 := by
    calc 4 * 2 ^ mwRank 6
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (6 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (6 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 6 (by norm_num)
      _ ≤ 8 * 1 := Nat.mul_le_mul h1 h2
      _ = 8 := by norm_num
  have hpow : 2 ^ mwRank 6 ≤ 2 := by omega
  have hle : mwRank 6 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ mwRank 6 := by omega
    have h4 : 4 ≤ 2 ^ mwRank 6 := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ mwRank 6 := Nat.pow_le_pow_right (by norm_num) hge2
    omega
  exact Nat.le_antisymm hle mwRank_6_ge_one

end RankOneE6

end Bsd389a1
