import Mathlib.Tactic
import Bsd389a1.TwoDescentMap
import Bsd389a1.CongruentRankBound
import Bsd389a1.RegulatorPositivity

/-!
# Algebraic Rank Lower Bounds for `E_5`, `E_6`, and `E_34` & Strict Positivity of `bsdRegulator`

Building directly on `Bsd389a1.TwoDescentMap`, `Bsd389a1.CongruentRankBound`, and
`Bsd389a1.RegulatorPositivity`, we formalize:

1. **Second 2-descent homomorphism** (`betaHom` and `deltaHom := alphaHom.prod betaHom`):
   `beta(x, y) = [x - n]` for `x ≠ n`, `beta(n, 0) = [2]`, `beta(0) = 1`.
2. **No 4-torsion on `E_n` for `n > 0`** (`En_no_order_four`, `En_two_pow_torsion_is_two_torsion`):
   no nonzero 2-torsion point lies in `2 • E_n(ℚ)`, hence `(2^k) • Q = 0 → Q + Q = 0`.
3. **2-descent linear-independence criterion & concrete rank bounds**:
   - `E5_point_non_torsion`, `E5_canonicalHeight_pos` (`rank(E_5) ≥ 1`, `P_5 = (-4, 6)`),
   - `E6_point_non_torsion`, `E6_canonicalHeight_pos` (`rank(E_6) ≥ 1`, `P_6 = (-3, 9)`),
   - `E34_rank_ge_two`, `E34_regulator_pos` (`rank(E_34) ≥ 2` and `0 < bsdRegulator 34 ![P_1, P_2]`
     with `P_1 = (-16, 120)` and `P_2 = (-2, 48)`).
-/

namespace Bsd389a1

open WeierstrassCurve

section NonSquareHelpers

lemma not_sqEquiv_of_neg_pos {a b : ℚ} (ha : a < 0) (hb : 0 < b) : ¬ SqEquiv a b := by
  rintro ⟨s, _, hab⟩
  have hnonneg : 0 ≤ b * s ^ 2 := mul_nonneg hb.le (sq_nonneg s)
  linarith

lemma not_sqEquiv_of_mul_eq_prime_mul_sq {a b q : ℚ} {p c : ℕ}
    (hp : p.Prime) (hpc : ¬ p ∣ c) (hq : q ≠ 0)
    (hmul : a * b = ((p * c : ℕ) : ℚ) * q ^ 2) : ¬ SqEquiv a b := by
  rintro ⟨s, _, hab⟩
  have hsq : (b * s / q) ^ 2 = ((p * c : ℕ) : ℚ) := by
    field_simp [hq]
    calc
      b ^ 2 * s ^ 2 = (b * s ^ 2) * b := by ring
      _ = a * b := by rw [← hab]
      _ = ((p * c : ℕ) : ℚ) * q ^ 2 := hmul
      _ = q ^ 2 * ((p * c : ℕ) : ℚ) := by ring
  set t : ℚ := b * s / q
  have hqd : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
  have hQ : (t.num : ℚ) ^ 2 = ((p * c : ℕ) : ℚ) * (t.den : ℚ) ^ 2 := by
    have h1 : ((t.num : ℚ) / t.den) ^ 2 = ((p * c : ℕ) : ℚ) := by
      simpa [Rat.num_div_den] using hsq
    field_simp [hqd] at h1
    linarith
  have hZ : t.num ^ 2 = ((p * c : ℕ) : ℤ) * (t.den : ℤ) ^ 2 := by exact_mod_cast hQ
  have hN : t.num.natAbs ^ 2 = p * c * t.den ^ 2 := by
    have h1 := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hp_num : p ∣ t.num.natAbs :=
    hp.dvd_of_dvd_pow ⟨c * t.den ^ 2, by rw [hN]; ring⟩
  obtain ⟨k, hk⟩ := hp_num
  have hcancel : p * k ^ 2 = c * t.den ^ 2 := by
    have h1 : p * (p * k ^ 2) = p * (c * t.den ^ 2) := by
      calc
        p * (p * k ^ 2) = (p * k) ^ 2 := by ring
        _ = t.num.natAbs ^ 2 := by rw [hk]
        _ = p * c * t.den ^ 2 := hN
        _ = p * (c * t.den ^ 2) := by ring
    exact Nat.mul_left_cancel hp.pos h1
  have hp_den : p ∣ t.den := by
    have hd : p ∣ c * t.den ^ 2 := ⟨k ^ 2, hcancel.symm⟩
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left hpc)
  have hp_gcd : p ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd ⟨k, hk⟩ hp_den
  rw [t.reduced] at hp_gcd
  exact hp.not_dvd_one hp_gcd

lemma not_sqEquiv_two_one : ¬ SqEquiv (2 : ℚ) 1 :=
  not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 2) (c := 1)
    Nat.prime_two (by decide) one_ne_zero (by norm_num)

end NonSquareHelpers

section BetaHomomorphism

/-- Second 2-descent map `β : E_n(ℚ) → ℚ` representing `E_n(ℚ) → ℚˣ / (ℚˣ)²`:
`0 ↦ 1`, `(n, 0) ↦ 2`, `(x, y) ↦ x - n` (`x ≠ n`). -/
def beta (n : ℚ) : (En n).toAffine.Point → ℚ
  | .zero => 1
  | .some x _ _ => if x = n then 2 else x - n

@[simp]
lemma beta_zero (n : ℚ) : beta n 0 = 1 := rfl

lemma beta_some_eq_n (n y : ℚ) (h : (En n).toAffine.Nonsingular n y) :
    beta n (.some n y h) = 2 := by
  simp [beta]

lemma beta_some_ne_n {n x y : ℚ} (hx : x ≠ n) (h : (En n).toAffine.Nonsingular x y) :
    beta n (.some x y h) = x - n := by
  simp [beta, hx]

lemma beta_ne_zero (n : ℚ) (P : (En n).toAffine.Point) : beta n P ≠ 0 := by
  rcases P with _ | ⟨x, y, _⟩
  · simp [beta]
  · by_cases hx : x = n
    · simp [beta, hx]
    · simp [beta, hx, sub_ne_zero.mpr hx]

lemma beta_neg (n : ℚ) (P : (En n).toAffine.Point) : beta n (-P) = beta n P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp [WeierstrassCurve.Affine.Point.neg_some, beta]

private lemma vieta_beta_identity {n x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) :
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 - x₁ - x₂
    let nu_n := y₁ - lam * (x₁ - n)
    (x₁ - n) * (x₂ - n) * (x₃ - n) = nu_n ^ 2 := by
  intro lam x₃ nu_n
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  dsimp only [nu_n, x₃, lam]
  field_simp [hdiff]
  linear_combination (x₂ - n) * (x₁ - x₂) * h1 - (x₁ - n) * (x₁ - x₂) * h2

private lemma nu_beta_zero_of_addX_eq {n x₁ y₁ x₂ y₂ : ℚ}
    (hx₁ : x₁ ≠ n) (hx₂ : x₂ ≠ n) (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂)
    (hx₃ : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = n) :
    (x₁ - n) * (x₂ - n) = 2 * n ^ 2 := by
  have hvieta := vieta_beta_identity hx h1 h2
  dsimp only at hvieta
  rw [hx₃, sub_self, mul_zero] at hvieta
  have hnu : y₁ - (y₁ - y₂) / (x₁ - x₂) * (x₁ - n) = 0 := sq_eq_zero_iff.mp hvieta.symm
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hcross : (x₁ - n) * y₂ = (x₂ - n) * y₁ := by
    field_simp [hdiff] at hnu
    linarith
  have hsq : (x₁ - n) ^ 2 * y₂ ^ 2 = (x₂ - n) ^ 2 * y₁ ^ 2 := by
    calc
      (x₁ - n) ^ 2 * y₂ ^ 2 = ((x₁ - n) * y₂) ^ 2 := by ring
      _ = ((x₂ - n) * y₁) ^ 2 := by rw [hcross]
      _ = (x₂ - n) ^ 2 * y₁ ^ 2 := by ring
  rw [h1, h2] at hsq
  have hfac : (x₁ - n) * (x₂ - n) * (x₁ - x₂) * ((x₁ - n) * (x₂ - n) - 2 * n ^ 2) = 0 := by
    linear_combination -hsq
  rcases mul_eq_zero.mp hfac with h_prod | hsub
  · rcases mul_eq_zero.mp h_prod with h12 | hdiff0
    · rcases mul_eq_zero.mp h12 with hx10 | hx20
      · exact absurd (sub_eq_zero.mp hx10) hx₁
      · exact absurd (sub_eq_zero.mp hx20) hx₂
    · exact absurd hdiff0 hdiff
  · linarith

private lemma doubleX_sub_n_eq_sq {n x y : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    doubleX n x y - n = ((x ^ 2 - 2 * n * x - n ^ 2) / (2 * y)) ^ 2 := by
  simp only [doubleX, doubleLam]
  field_simp [hy]
  rw [hcurve]
  ring

private lemma addX_from_n {n x₂ y₂ : ℚ} (hx₂ : x₂ ≠ n)
    (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) :
    (En n).toAffine.addX n x₂ ((En n).toAffine.slope n x₂ 0 y₂) - n =
      2 * n ^ 2 / (x₂ - n) := by
  have hx : n ≠ x₂ := hx₂.symm
  have hdiff : x₂ - n ≠ 0 := sub_ne_zero.mpr hx₂
  simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, hx]
  field_simp [hdiff]
  rw [h2]
  ring

private lemma beta_add_self_of_Y_ne {n x y : ℚ} (hn : n ≠ 0)
    (hy : y ≠ (En n).toAffine.negY x y) (h : (En n).toAffine.Nonsingular x y) :
    SqEquiv (beta n (.some x y h + .some x y h))
      (beta n (.some x y h) * beta n (.some x y h)) := by
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy0]
  have hy' : y ≠ -y := by
    simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy
  have hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x := (En_equation_iff n x y).mp h.1
  have haddX : (En n).toAffine.addX x x ((En n).toAffine.slope x x y y) = doubleX n x y := by
    simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hy', doubleX, doubleLam]
    field_simp [hy0]; ring
  have hsub_sq : doubleX n x y - n = ((x ^ 2 - 2 * n * x - n ^ 2) / (2 * y)) ^ 2 :=
    doubleX_sub_n_eq_sq hy0 hcurve
  have hnum0 : x ^ 2 - 2 * n * x - n ^ 2 ≠ 0 := by
    intro h0
    have hsq : 2 = 1 * ((x - n) / n) ^ 2 := by
      field_simp [hn]
      linear_combination -h0
    have hs0 : (x - n) / n ≠ 0 := by
      intro hs
      rw [hs, zero_pow two_ne_zero, mul_zero] at hsq
      norm_num at hsq
    exact not_sqEquiv_two_one ⟨(x - n) / n, hs0, hsq⟩
  have hx3_ne : doubleX n x y ≠ n := by
    intro heq
    rw [heq, sub_self] at hsub_sq
    have h0 : (x ^ 2 - 2 * n * x - n ^ 2) / (2 * y) = 0 := sq_eq_zero_iff.mp hsub_sq.symm
    exact hnum0 ((div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero two_ne_zero hy0))
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy, beta_some_ne_n (haddX ▸ hx3_ne)]
  rw [haddX, hsub_sq]
  have hb0 : beta n (.some x y h) ≠ 0 := beta_ne_zero n _
  have hs0 : (x ^ 2 - 2 * n * x - n ^ 2) / (2 * y) / beta n (.some x y h) ≠ 0 :=
    div_ne_zero (div_ne_zero hnum0 (mul_ne_zero two_ne_zero hy0)) hb0
  refine ⟨(x ^ 2 - 2 * n * x - n ^ 2) / (2 * y) / beta n (.some x y h), hs0, ?_⟩
  field_simp [hb0]

private lemma beta_add_from_n {n x₂ y₂ : ℚ} (hn : n ≠ 0) (hx₂ : x₂ ≠ n)
    (h1 : (En n).toAffine.Nonsingular n 0) (h2 : (En n).toAffine.Nonsingular x₂ y₂) :
    SqEquiv (beta n (.some n 0 h1 + .some x₂ y₂ h2))
      (beta n (.some n 0 h1) * beta n (.some x₂ y₂ h2)) := by
  have hx : n ≠ x₂ := hx₂.symm
  have hcurve2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂ := (En_equation_iff n x₂ y₂).mp h2.1
  have hsub := addX_from_n hx₂ hcurve2
  have hdiff : x₂ - n ≠ 0 := sub_ne_zero.mpr hx₂
  have hx3_ne : (En n).toAffine.addX n x₂ ((En n).toAffine.slope n x₂ 0 y₂) ≠ n := by
    intro heq
    rw [heq, sub_self] at hsub
    have hnum : 2 * n ^ 2 = 0 := (div_eq_zero_iff.mp hsub.symm).resolve_right hdiff
    have : n ^ 2 = 0 := by linarith
    exact hn (sq_eq_zero_iff.mp this)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, beta_some_ne_n hx3_ne,
      beta_some_eq_n, beta_some_ne_n hx₂, hsub]
  refine ⟨n / (x₂ - n), div_ne_zero hn hdiff, ?_⟩
  field_simp [hdiff]

private lemma beta_add_of_X_ne_not_n {n x₁ y₁ x₂ y₂ : ℚ} (hn : n ≠ 0)
    (hx₁ : x₁ ≠ n) (hx₂ : x₂ ≠ n) (hx : x₁ ≠ x₂)
    (h1 : (En n).toAffine.Nonsingular x₁ y₁) (h2 : (En n).toAffine.Nonsingular x₂ y₂) :
    SqEquiv (beta n (.some x₁ y₁ h1 + .some x₂ y₂ h2))
      (beta n (.some x₁ y₁ h1) * beta n (.some x₂ y₂ h2)) := by
  have hcurve1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h1.1
  have hcurve2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂ := (En_equation_iff n x₂ y₂).mp h2.1
  have haddX_eq : (En n).toAffine.addX x₁ x₂ ((En n).toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
    simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hx]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, beta_some_ne_n hx₁, beta_some_ne_n hx₂]
  simp only [beta, haddX_eq]
  set x₃ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  by_cases hx₃ : x₃ = n
  · simp only [hx₃, ↓reduceIte]
    have hprod : (x₁ - n) * (x₂ - n) = 2 * n ^ 2 :=
      nu_beta_zero_of_addX_eq hx₁ hx₂ hx hcurve1 hcurve2 hx₃
    rw [hprod]
    refine ⟨1 / n, one_div_ne_zero hn, ?_⟩
    field_simp [hn]
  · simp only [hx₃, ↓reduceIte]
    have hvieta := vieta_beta_identity hx hcurve1 hcurve2
    dsimp only at hvieta
    set nu_n := y₁ - (y₁ - y₂) / (x₁ - x₂) * (x₁ - n)
    change (x₁ - n) * (x₂ - n) * (x₃ - n) = nu_n ^ 2 at hvieta
    have hx1n : x₁ - n ≠ 0 := sub_ne_zero.mpr hx₁
    have hx2n : x₂ - n ≠ 0 := sub_ne_zero.mpr hx₂
    have hx3n : x₃ - n ≠ 0 := sub_ne_zero.mpr hx₃
    have hnu0 : nu_n ≠ 0 := by
      intro hnu
      apply mul_ne_zero (mul_ne_zero hx1n hx2n) hx3n
      rw [hvieta, hnu]
      ring
    have h12 : (x₁ - n) * (x₂ - n) ≠ 0 := mul_ne_zero hx1n hx2n
    refine ⟨nu_n / ((x₁ - n) * (x₂ - n)), div_ne_zero hnu0 h12, ?_⟩
    calc
      x₃ - n = ((x₁ - n) * (x₂ - n) * (x₃ - n)) / ((x₁ - n) * (x₂ - n)) := by field_simp [h12]
      _ = nu_n ^ 2 / ((x₁ - n) * (x₂ - n)) := by rw [hvieta]
      _ = ((x₁ - n) * (x₂ - n)) * (nu_n / ((x₁ - n) * (x₂ - n))) ^ 2 := by field_simp [h12]

theorem beta_add_sq_equiv {n : ℚ} (hn : n ≠ 0) (P Q : (En n).toAffine.Point) :
    SqEquiv (beta n (P + Q)) (beta n P * beta n Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change SqEquiv (beta n (0 + Q)) (beta n 0 * beta n Q)
    rw [zero_add, beta_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change SqEquiv (beta n (.some x₁ y₁ h₁ + 0)) (beta n (.some x₁ y₁ h₁) * beta n 0)
    rw [add_zero, beta_zero, mul_one]
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = (En n).toAffine.negY x₁ y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy, beta_zero]
      have hβ : beta n (.some x₁ y₁ h₁) = beta n (.some x₁ y₂ h₂) := by simp [beta]
      rw [hβ]
      have hb0 : beta n (.some x₁ y₂ h₂) ≠ 0 := beta_ne_zero n _
      refine ⟨(beta n (.some x₁ y₂ h₂))⁻¹, inv_ne_zero hb0, ?_⟩
      field_simp [hb0]
    · have hy_eq : y₁ = y₂ := by
        have e1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h₁.1
        have e2 : y₂ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₂).mp h₂.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
        · rfl
        · exfalso
          apply hy
          simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg
      subst hy_eq
      exact beta_add_self_of_Y_ne hn hy h₁
  · by_cases hx₁ : x₁ = n
    · have hy₁ : y₁ = 0 := by
        have e1 : y₁ ^ 2 = 0 := by
          have hq := (En_equation_iff n x₁ y₁).mp h₁.1
          rw [hx₁] at hq
          linarith
        exact sq_eq_zero_iff.mp e1
      have hP_eq : (Affine.Point.some x₁ y₁ h₁ : (En n).toAffine.Point) =
          .some n 0 (En_nonsingular_of_eq hn (by ring)) := by
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx₁, hy₁⟩
      rw [hP_eq]
      exact beta_add_from_n hn (fun h_eq => hx (hx₁.trans h_eq.symm)) _ h₂
    · by_cases hx₂ : x₂ = n
      · have hy₂ : y₂ = 0 := by
          have e2 : y₂ ^ 2 = 0 := by
            have hq := (En_equation_iff n x₂ y₂).mp h₂.1
            rw [hx₂] at hq
            linarith
          exact sq_eq_zero_iff.mp e2
        have hQ_eq : (Affine.Point.some x₂ y₂ h₂ : (En n).toAffine.Point) =
            .some n 0 (En_nonsingular_of_eq hn (by ring)) := by
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx₂, hy₂⟩
        rw [add_comm (Affine.Point.some x₁ y₁ h₁ : (En n).toAffine.Point) (.some x₂ y₂ h₂),
          mul_comm (beta n (.some x₁ y₁ h₁)) (beta n (.some x₂ y₂ h₂)), hQ_eq]
        exact beta_add_from_n hn hx₁ _ h₁
      · exact beta_add_of_X_ne_not_n hn hx₁ hx₂ hx h₁ h₂

/-- Second 2-descent group homomorphism `betaHom : E_n(ℚ) →+ Additive SqClass`. -/
noncomputable def betaHom {n : ℚ} (hn : n ≠ 0) :
    (En n).toAffine.Point →+ Additive SqClass where
  toFun P := Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta n P) (beta_ne_zero n P)))
  map_zero' := by
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta n 0) (beta_ne_zero n 0))) = 0
    have hu : Units.mk0 (beta n 0) (beta_ne_zero n 0) = 1 := by
      ext
      simp
    rw [hu, QuotientGroup.mk_one]
    rfl
  map_add' P Q := by
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [quotient_mk_eq_iff_sqEquiv]
    simpa using beta_add_sq_equiv hn P Q

/-- Combined 2-descent homomorphism `δ : E_n(ℚ) →+ (ℚˣ / (ℚˣ)²) × (ℚˣ / (ℚˣ)²)`. -/
noncomputable def deltaHom {n : ℚ} (hn : n ≠ 0) :
    (En n).toAffine.Point →+ Additive SqClass × Additive SqClass :=
  (alphaHom hn).prod (betaHom hn)

lemma alphaHom_eq_iff {n : ℚ} (_hn : n ≠ 0) (P Q : (En n).toAffine.Point) :
    alphaHom _hn P = alphaHom _hn Q ↔ SqEquiv (alpha n P) (alpha n Q) := by
  change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha n P) (alpha_ne_zero n P))) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha n Q) (alpha_ne_zero n Q))) ↔
    SqEquiv (alpha n P) (alpha n Q)
  rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]

lemma alphaHom_eq_zero_iff {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    alphaHom hn P = 0 ↔ SqEquiv (alpha n P) 1 := by
  simpa [map_zero, alpha_zero] using alphaHom_eq_iff hn P 0

lemma betaHom_eq_iff {n : ℚ} (_hn : n ≠ 0) (P Q : (En n).toAffine.Point) :
    betaHom _hn P = betaHom _hn Q ↔ SqEquiv (beta n P) (beta n Q) := by
  change Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta n P) (beta_ne_zero n P))) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta n Q) (beta_ne_zero n Q))) ↔
    SqEquiv (beta n P) (beta n Q)
  rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]

lemma betaHom_eq_zero_iff {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    betaHom hn P = 0 ↔ SqEquiv (beta n P) 1 := by
  simpa [map_zero, beta_zero] using betaHom_eq_iff hn P 0

lemma deltaHom_two_mul {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    deltaHom hn (P + P) = 0 := by
  ext
  · change alphaHom hn (P + P) = 0
    exact AddMonoidHom.mem_ker.mp (two_mul_mem_ker_alphaHom hn P)
  · change betaHom hn (P + P) = 0
    rw [betaHom_eq_zero_iff]
    exact (beta_add_sq_equiv hn P P).trans ⟨beta n P, beta_ne_zero n P, by ring⟩

end BetaHomomorphism

section NoFourTorsionAndDescentCriterion

/-- For every `n > 0`, no nonzero `2`-torsion point of `E_n(ℚ)` lies in `2 • E_n(ℚ)`
(in particular, `E_n(ℚ)` has no rational points of order `4`). -/
theorem En_no_order_four {n : ℤ} (hn : 0 < n) (Q R : (En (n : ℚ)).toAffine.Point)
    (hQ2 : Q + Q = 0) (hQR : Q = R + R) : Q = 0 := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hdelta : deltaHom hnQ Q = 0 := by
    rw [hQR]
    exact deltaHom_two_mul hnQ R
  rcases (En_two_torsion_iff hnQ Q).mp hQ2 with h | h | h | h
  · exact h
  · exfalso
    rw [h] at hdelta
    have ha : alphaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) = 0 :=
      congrArg Prod.fst hdelta
    have hsq := (alphaHom_eq_zero_iff hnQ _).mp ha
    rw [alpha_some_zero] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
  · exfalso
    rw [h] at hdelta
    have hb : betaHom hnQ (.some (n : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))) = 0 :=
      congrArg Prod.snd hdelta
    have hsq := (betaHom_eq_zero_iff hnQ _).mp hb
    rw [beta_some_eq_n] at hsq
    exact not_sqEquiv_two_one hsq
  · exfalso
    rw [h] at hdelta
    have ha : alphaHom hnQ (.some (-(n : ℚ)) 0 (En_nonsingular_of_eq hnQ (by ring))) = 0 :=
      congrArg Prod.fst hdelta
    have hsq := (alphaHom_eq_zero_iff hnQ _).mp ha
    rw [alpha_some_ne_zero (neg_ne_zero.mpr hnQ)] at hsq
    exact not_sqEquiv_of_neg_pos (neg_lt_zero.mpr hn_pos) one_pos hsq

/-- For every `n > 0` and any `k : ℕ`, if `(2 ^ k) • Q = 0`, then `Q + Q = 0`. -/
theorem En_two_pow_torsion_is_two_torsion {n : ℤ} (hn : 0 < n) (k : ℕ)
    (Q : (En (n : ℚ)).toAffine.Point) (hQ : (2 ^ k) • Q = 0) :
    Q + Q = 0 := by
  induction k generalizing Q with
  | zero =>
      simp only [pow_zero, one_nsmul] at hQ
      rw [hQ, add_zero]
  | succ k ih =>
      have h2Q : (2 ^ k) • (Q + Q) = 0 := by
        calc
          (2 ^ k) • (Q + Q) = (2 ^ k) • (2 • Q) := by rw [two_nsmul]
          _ = (2 * 2 ^ k) • Q := (mul_nsmul Q 2 (2 ^ k)).symm
          _ = (2 ^ (k + 1)) • Q := by rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
          _ = 0 := hQ
      have h4Q : (Q + Q) + (Q + Q) = 0 := ih (Q + Q) h2Q
      exact En_no_order_four hn (Q + Q) Q h4Q rfl

private lemma factor_pow_two_of_ne_zero {r : ℕ} (c : Fin r → ℤ) (hc : c ≠ 0) :
    ∃ (k : ℕ) (c' : Fin r → ℤ), (∃ i, ¬ (2 : ℤ) ∣ c' i) ∧ ∀ i, c i = 2 ^ k * c' i := by
  have hstrong : ∀ s : ℕ, ∀ c : Fin r → ℤ, c ≠ 0 → (∑ i, (c i).natAbs) = s →
      ∃ (k : ℕ) (c' : Fin r → ℤ), (∃ i, ¬ (2 : ℤ) ∣ c' i) ∧ ∀ i, c i = 2 ^ k * c' i := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro c hc hs
      by_cases hall : ∀ i, (2 : ℤ) ∣ c i
      · let d : Fin r → ℤ := fun i => c i / 2
        have hd_mul : ∀ i, c i = 2 * d i := fun i => by
          obtain ⟨m, hm⟩ := hall i
          dsimp only [d]
          omega
        have hd_ne : d ≠ 0 := by
          intro hd0
          apply hc
          ext i
          rw [hd_mul i, congrFun hd0 i]
          simp
        have hs_pos : 0 < s := by
          rw [← hs]
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by
            by_contra h0
            push Not at h0
            exact hc (funext h0)
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨i₀, Finset.mem_univ i₀, Int.natAbs_pos.mpr hi₀⟩
        have hd_sum_lt : (∑ i, (d i).natAbs) < s := by
          rw [← hs]
          have hsum_c : ∑ i, (c i).natAbs = 2 * ∑ i, (d i).natAbs := by
            calc
              ∑ i, (c i).natAbs = ∑ i, (2 * d i).natAbs := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hd_mul i]
              _ = ∑ i, 2 * (d i).natAbs := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp [Int.natAbs_mul]
              _ = 2 * ∑ i, (d i).natAbs := (Finset.mul_sum _ _ _).symm
          have hd_pos : 0 < ∑ i, (d i).natAbs := by omega
          omega
        obtain ⟨k, c', hc'_odd, hc'_eq⟩ := ih (∑ i, (d i).natAbs) hd_sum_lt d hd_ne rfl
        refine ⟨k + 1, c', hc'_odd, fun i => ?_⟩
        rw [hd_mul i, hc'_eq i, pow_succ']
        ring
      · push Not at hall
        exact ⟨0, c, hall, fun i => by simp⟩
  exact hstrong (∑ i, (c i).natAbs) c hc rfl

private lemma deltaHom_zsmul_even {n : ℤ} (hn : n ≠ 0) (q : ℤ)
    (P : (En (n : ℚ)).toAffine.Point) :
    deltaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) ((2 * q) • P) = 0 := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  calc
    deltaHom hnQ ((2 * q) • P) = deltaHom hnQ ((q • P) + (q • P)) := by
        rw [← two_zsmul, ← mul_zsmul]
    _ = 0 := deltaHom_two_mul hnQ (q • P)

/-- **Zero-Mazur 2-descent linear-independence criterion**:
if every nonempty subset sum of `Ps : Fin r → E_n(ℚ)` (`n > 0`) has `deltaHom` image
outside the 4-element torsion image set, then `Ps` is `ℤ`-linearly independent. -/
theorem linearIndependent_of_deltaHom_descent {n : ℤ} (hn : 0 < n) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point)
    (hsep : ∀ e : Fin r → ℤ, (∀ i, e i = 0 ∨ e i = 1) → e ≠ 0 →
      let hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      let Q := ∑ i, e i • Ps i
      deltaHom hnQ Q ≠ 0 ∧
      deltaHom hnQ Q ≠ deltaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
      deltaHom hnQ Q ≠ deltaHom hnQ (.some (n : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
      deltaHom hnQ Q ≠ deltaHom hnQ (.some (-(n : ℚ)) 0 (En_nonsingular_of_eq hnQ (by ring)))) :
    LinearIndependent ℤ Ps := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fintype.linearIndependent_iff]
  intro c hc_sum
  by_contra hc_ne
  have hc_ne' : c ≠ 0 := fun h0 => hc_ne (fun i => congrFun h0 i)
  obtain ⟨k, c', hc'_odd, hc_eq⟩ := factor_pow_two_of_ne_zero c hc_ne'
  let Q : (En (n : ℚ)).toAffine.Point := ∑ i, c' i • Ps i
  have hkQ : (2 ^ k) • Q = 0 := by
    calc
      (2 ^ k) • Q = ((2 ^ k : ℕ) : ℤ) • (∑ i, c' i • Ps i) := (natCast_zsmul _ _).symm
      _ = ∑ i, ((2 : ℤ) ^ k * c' i) • Ps i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_smul]
          push_cast
          rfl
      _ = ∑ i, c i • Ps i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc_eq i]
      _ = 0 := hc_sum
  have hQ2 : Q + Q = 0 := En_two_pow_torsion_is_two_torsion hn k Q hkQ
  let q : Fin r → ℤ := fun i => c' i / 2
  let e : Fin r → ℤ := fun i => c' i % 2
  have he01 : ∀ i, e i = 0 ∨ e i = 1 := fun i => by
    dsimp only [e]
    omega
  have he_ne : e ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hc'_odd
    intro he0
    have hei : c' i₀ % 2 = 0 := congrFun he0 i₀
    exact hi₀ (Int.dvd_of_emod_eq_zero hei)
  have hQ_decomp : Q = (∑ i, (2 * q i) • Ps i) + (∑ i, e i • Ps i) := by
    dsimp only [Q, q, e]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_zsmul, Int.mul_ediv_add_emod]
  have hdelta_eq : deltaHom hnQ Q = deltaHom hnQ (∑ i, e i • Ps i) := by
    rw [hQ_decomp, map_add]
    have heven : deltaHom hnQ (∑ i, (2 * q i) • Ps i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => deltaHom_zsmul_even hn.ne' (q i) (Ps i)
    rw [heven, zero_add]
  have hcontra := hsep e he01 he_ne
  dsimp only at hcontra
  rcases (En_two_torsion_iff hnQ Q).mp hQ2 with h | h | h | h
  · exact hcontra.1 (by rw [← hdelta_eq, h, map_zero])
  · exact hcontra.2.1 (by rw [← hdelta_eq, h])
  · exact hcontra.2.2.1 (by rw [← hdelta_eq, h])
  · exact hcontra.2.2.2 (by rw [← hdelta_eq, h])

end NoFourTorsionAndDescentCriterion

section ConcreteRankLowerBounds

private lemma E5_P_ns : (En 5).toAffine.Nonsingular (-4) 6 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

def E5_P : (En 5).toAffine.Point := .some (-4) 6 E5_P_ns

theorem E5_linearIndependent : LinearIndependent ℤ ![E5_P] := by
  refine linearIndependent_of_deltaHom_descent (n := 5) (by norm_num) ![E5_P] fun e he01 he_ne => ?_
  have he0 : e 0 = 1 := by
    rcases he01 0 with h0 | h1
    · exfalso; apply he_ne; ext i; fin_cases i; exact h0
    · exact h1
  have hQ : (∑ i : Fin 1, e i • (![E5_P] i)) = E5_P := by
    simp [he0]
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have ha : alphaHom (by norm_num : (5 : ℚ) ≠ 0) E5_P = 0 := congrArg Prod.fst heq
    have hsq := (alphaHom_eq_zero_iff (by norm_num) E5_P).mp ha
    simp only [E5_P, alpha_some_ne_zero (by norm_num : (-4 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
  · intro heq
    have hb : betaHom (by norm_num : (5 : ℚ) ≠ 0) E5_P =
        betaHom (n := 5) (by norm_num) (.some 0 0 (En_nonsingular_of_eq (n := 5) (by norm_num) (by ring))) :=
      congrArg Prod.snd heq
    have hsq := (betaHom_eq_iff (by norm_num) E5_P _).mp hb
    simp only [E5_P, beta_some_ne_n (by norm_num : (-4 : ℚ) ≠ 5),
      beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 5)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 3) (p := 5) (c := 1)
      (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · intro heq
    have ha : alphaHom (by norm_num : (5 : ℚ) ≠ 0) E5_P =
        alphaHom (n := 5) (by norm_num) (.some 5 0 (En_nonsingular_of_eq (n := 5) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (by norm_num) E5_P _).mp ha
    simp only [E5_P, alpha_some_ne_zero (by norm_num : (-4 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (5 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
  · intro heq
    have ha : alphaHom (by norm_num : (5 : ℚ) ≠ 0) E5_P =
        alphaHom (n := 5) (by norm_num) (.some (-5) 0 (En_nonsingular_of_eq (n := 5) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (by norm_num) E5_P _).mp ha
    simp only [E5_P, alpha_some_ne_zero (by norm_num : (-4 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (-5 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 2) (p := 5) (c := 1)
      (by norm_num) (by decide) (by norm_num) (by norm_num) hsq

/-- `P_5 = (-4, 6)` has infinite order on `E_5 : y^2 = x^3 - 25 x`. -/
theorem E5_point_non_torsion : ∀ m : ℤ, m ≠ 0 → m • E5_P ≠ 0 := by
  intro m hm h0
  have hsum : (∑ i : Fin 1, (![m] i) • (![E5_P] i)) = 0 := by
    simpa [Fin.sum_univ_one] using h0
  have h00 := (Fintype.linearIndependent_iff.mp E5_linearIndependent) ![m] hsum 0
  exact hm h00

theorem E5_canonicalHeight_pos : 0 < canonicalHeight 5 E5_P := by
  have hne : canonicalHeight 5 E5_P ≠ 0 := by
    intro h0
    obtain ⟨m, hm_pos, hm0⟩ := (canonicalHeight_eq_zero_iff_torsion (by norm_num) E5_P).mp h0
    exact E5_point_non_torsion m (by exact_mod_cast hm_pos.ne') (by simpa using hm0)
  exact lt_of_le_of_ne (canonicalHeight_nonneg (by norm_num) E5_P) (Ne.symm hne)

private lemma E6_P_ns : (En 6).toAffine.Nonsingular (-3) 9 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

def E6_P : (En 6).toAffine.Point := .some (-3) 9 E6_P_ns

theorem E6_linearIndependent : LinearIndependent ℤ ![E6_P] := by
  refine linearIndependent_of_deltaHom_descent (n := 6) (by norm_num) ![E6_P] fun e he01 he_ne => ?_
  have he0 : e 0 = 1 := by
    rcases he01 0 with h0 | h1
    · exfalso; apply he_ne; ext i; fin_cases i; exact h0
    · exact h1
  have hQ : (∑ i : Fin 1, e i • (![E6_P] i)) = E6_P := by
    simp [he0]
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have ha : alphaHom (by norm_num : (6 : ℚ) ≠ 0) E6_P = 0 := congrArg Prod.fst heq
    have hsq := (alphaHom_eq_zero_iff (by norm_num) E6_P).mp ha
    simp only [E6_P, alpha_some_ne_zero (by norm_num : (-3 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
  · intro heq
    have ha : alphaHom (by norm_num : (6 : ℚ) ≠ 0) E6_P =
        alphaHom (n := 6) (by norm_num) (.some 0 0 (En_nonsingular_of_eq (n := 6) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (by norm_num) E6_P _).mp ha
    simp only [E6_P, alpha_some_ne_zero (by norm_num : (-3 : ℚ) ≠ 0), alpha_some_zero] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 1) (p := 3) (c := 1)
      (by norm_num) (by decide) one_ne_zero (by norm_num) hsq
  · intro heq
    have ha : alphaHom (by norm_num : (6 : ℚ) ≠ 0) E6_P =
        alphaHom (n := 6) (by norm_num) (.some 6 0 (En_nonsingular_of_eq (n := 6) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (by norm_num) E6_P _).mp ha
    simp only [E6_P, alpha_some_ne_zero (by norm_num : (-3 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (6 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
  · intro heq
    have ha : alphaHom (by norm_num : (6 : ℚ) ≠ 0) E6_P =
        alphaHom (n := 6) (by norm_num) (.some (-6) 0 (En_nonsingular_of_eq (n := 6) (by norm_num) (by ring))) :=
      congrArg Prod.fst heq
    have hsq := (alphaHom_eq_iff (by norm_num) E6_P _).mp ha
    simp only [E6_P, alpha_some_ne_zero (by norm_num : (-3 : ℚ) ≠ 0),
      alpha_some_ne_zero (by norm_num : (-6 : ℚ) ≠ 0)] at hsq
    exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 3) (p := 2) (c := 1)
      Nat.prime_two (by decide) (by norm_num) (by norm_num) hsq

/-- `P_6 = (-3, 9)` has infinite order on `E_6 : y^2 = x^3 - 36 x`. -/
theorem E6_point_non_torsion : ∀ m : ℤ, m ≠ 0 → m • E6_P ≠ 0 := by
  intro m hm h0
  have hsum : (∑ i : Fin 1, (![m] i) • (![E6_P] i)) = 0 := by
    simpa [Fin.sum_univ_one] using h0
  have h00 := (Fintype.linearIndependent_iff.mp E6_linearIndependent) ![m] hsum 0
  exact hm h00

theorem E6_canonicalHeight_pos : 0 < canonicalHeight 6 E6_P := by
  have hne : canonicalHeight 6 E6_P ≠ 0 := by
    intro h0
    obtain ⟨m, hm_pos, hm0⟩ := (canonicalHeight_eq_zero_iff_torsion (by norm_num) E6_P).mp h0
    exact E6_point_non_torsion m (by exact_mod_cast hm_pos.ne') (by simpa using hm0)
  exact lt_of_le_of_ne (canonicalHeight_nonneg (by norm_num) E6_P) (Ne.symm hne)

private lemma E34_P1_ns : (En 34).toAffine.Nonsingular (-16) 120 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

private lemma E34_P2_ns : (En 34).toAffine.Nonsingular (-2) 48 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

def E34_P1 : (En 34).toAffine.Point := .some (-16) 120 E34_P1_ns
def E34_P2 : (En 34).toAffine.Point := .some (-2) 48 E34_P2_ns

private lemma E34_P1_add_P2_eq :
    E34_P1 + E34_P2 =
      .some (2178 / 49) (65472 / 343) (En_nonsingular_of_eq (by norm_num) (by norm_num)) := by
  have hx : (-16 : ℚ) ≠ -2 := by norm_num
  rw [E34_P1, E34_P2, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [En, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- **Rank `≥ 2` on `E_34 : y^2 = x^3 - 1156 x`**:
`P_1 = (-16, 120)` and `P_2 = (-2, 48)` are `ℤ`-linearly independent. -/
theorem E34_rank_ge_two : LinearIndependent ℤ ![E34_P1, E34_P2] := by
  refine linearIndependent_of_deltaHom_descent (n := 34) (by norm_num) ![E34_P1, E34_P2]
    fun e he01 he_ne => ?_
  rcases he01 0 with h0 | h0 <;> rcases he01 1 with h1 | h1
  · exfalso
    apply he_ne
    ext i
    fin_cases i <;> assumption
  · have hQ : (∑ i : Fin 2, e i • (![E34_P1, E34_P2] i)) = E34_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P2 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (by norm_num) E34_P2).mp ha
      simp only [E34_P2, alpha_some_ne_zero (by norm_num : (-2 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P2 =
          betaHom (n := 34) (by norm_num) (.some 0 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (by norm_num) E34_P2 _).mp hb
      simp only [E34_P2, beta_some_ne_n (by norm_num : (-2 : ℚ) ≠ 34),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 34)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 6) (p := 17) (c := 2)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P2 =
          alphaHom (n := 34) (by norm_num) (.some 34 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) E34_P2 _).mp ha
      simp only [E34_P2, alpha_some_ne_zero (by norm_num : (-2 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P2 =
          alphaHom (n := 34) (by norm_num) (.some (-34) 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) E34_P2 _).mp ha
      simp only [E34_P2, alpha_some_ne_zero (by norm_num : (-2 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 2) (p := 17) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · have hQ : (∑ i : Fin 2, e i • (![E34_P1, E34_P2] i)) = E34_P1 := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [hQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P1 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (by norm_num) E34_P1).mp ha
      simp only [E34_P1, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) one_pos hsq
    · intro heq
      have hb : betaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P1 =
          betaHom (n := 34) (by norm_num) (.some 0 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.snd heq
      have hsq := (betaHom_eq_iff (by norm_num) E34_P1 _).mp hb
      simp only [E34_P1, beta_some_ne_n (by norm_num : (-16 : ℚ) ≠ 34),
        beta_some_ne_n (by norm_num : (0 : ℚ) ≠ 34)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 10) (p := 17) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P1 =
          alphaHom (n := 34) (by norm_num) (.some 34 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) E34_P1 _).mp ha
      simp only [E34_P1, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) E34_P1 =
          alphaHom (n := 34) (by norm_num) (.some (-34) 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) E34_P1 _).mp ha
      simp only [E34_P1, alpha_some_ne_zero (by norm_num : (-16 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 4) (p := 17) (c := 2)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
  · have hQ : (∑ i : Fin 2, e i • (![E34_P1, E34_P2] i)) = E34_P1 + E34_P2 := by
      simp [Fin.sum_univ_two, h0, h1]
    set P12 : (En 34).toAffine.Point :=
      .some (2178 / 49) (65472 / 343) (En_nonsingular_of_eq (by norm_num) (by norm_num))
    rw [hQ, E34_P1_add_P2_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) P12 = 0 := congrArg Prod.fst heq
      have hsq := (alphaHom_eq_zero_iff (by norm_num) P12).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (2178 / 49 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 33 / 7) (p := 2) (c := 1)
        Nat.prime_two (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) P12 =
          alphaHom (n := 34) (by norm_num) (.some 0 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (2178 / 49 : ℚ) ≠ 0), alpha_some_zero] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) P12 =
          alphaHom (n := 34) (by norm_num) (.some 34 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (2178 / 49 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_mul_eq_prime_mul_sq (q := 66 / 7) (p := 17) (c := 1)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hsq
    · intro heq
      have ha : alphaHom (by norm_num : (34 : ℚ) ≠ 0) P12 =
          alphaHom (n := 34) (by norm_num) (.some (-34) 0 (En_nonsingular_of_eq (n := 34) (by norm_num) (by ring))) :=
        congrArg Prod.fst heq
      have hsq := (alphaHom_eq_iff (by norm_num) P12 _).mp ha
      simp only [P12, alpha_some_ne_zero (by norm_num : (2178 / 49 : ℚ) ≠ 0),
        alpha_some_ne_zero (by norm_num : (-34 : ℚ) ≠ 0)] at hsq
      exact not_sqEquiv_of_neg_pos (by norm_num) (by norm_num) hsq.symm

/-- **Strictly positive `2 × 2` BSD regulator on `E_34`**:
`0 < bsdRegulator 34 ![(-16, 120), (-2, 48)]`. -/
theorem E34_regulator_pos : 0 < bsdRegulator 34 ![E34_P1, E34_P2] :=
  bsdRegulator_pos (by norm_num) ![E34_P1, E34_P2] E34_rank_ge_two

end ConcreteRankLowerBounds

end Bsd389a1
