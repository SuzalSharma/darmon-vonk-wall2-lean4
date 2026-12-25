import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic
import Bsd389a1.TwoIsogeny

/-!
# The 2-Descent Square-Class Homomorphism on `E_n : y^2 = x^3 - n^2 x`

We formalize the 2-descent map `α : E_n(ℚ) → ℚˣ / (ℚˣ)²` given by:
- `α(𝒪) = 1`
- `α(0, 0) = -1`
- `α(x, y) = x` for `x ≠ 0`

and prove the fundamental multiplicative square-class homomorphism property
`α(P + Q) ≡ α(P) * α(Q) (mod (ℚˣ)²)` for all `P, Q : (En n).toAffine.Point` (`n ≠ 0`),
packaging `α` as a genuine group homomorphism `(En n).toAffine.Point →+ Additive (ℚˣ ⧸ sqSubgroup)`.
-/

namespace Bsd389a1

open WeierstrassCurve

section SquareClass

/-- Equivalence modulo nonzero rational squares: `u = v * s^2` for some `s ≠ 0`. -/
def SqEquiv (u v : ℚ) : Prop :=
  ∃ s : ℚ, s ≠ 0 ∧ u = v * s ^ 2

@[refl]
lemma SqEquiv.refl (u : ℚ) : SqEquiv u u :=
  ⟨1, one_ne_zero, by ring⟩

lemma SqEquiv.symm {u v : ℚ} (h : SqEquiv u v) : SqEquiv v u := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
  field_simp [hs]

lemma SqEquiv.trans {u v w : ℚ} (h1 : SqEquiv u v) (h2 : SqEquiv v w) : SqEquiv u w := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨s * t, mul_ne_zero hs ht, by ring⟩

lemma SqEquiv.mul {u₁ u₂ v₁ v₂ : ℚ} (h1 : SqEquiv u₁ v₁) (h2 : SqEquiv u₂ v₂) :
    SqEquiv (u₁ * u₂) (v₁ * v₂) := by
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨s * t, mul_ne_zero hs ht, by ring⟩

/-- Subgroup of squares `(ℚˣ)²` inside `ℚˣ`. -/
def sqSubgroup : Subgroup ℚˣ where
  carrier := { u | ∃ s : ℚˣ, u = s ^ 2 }
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s * t, (mul_pow s t 2).symm⟩
  one_mem' := ⟨1, (one_pow 2).symm⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s⁻¹, (inv_pow s 2).symm⟩

/-- Quotient of `ℚˣ` by nonzero rational squares `ℚˣ / (ℚˣ)²`. -/
abbrev SqClass := ℚˣ ⧸ sqSubgroup

lemma sqSubgroup_mem_iff {u : ℚˣ} : u ∈ sqSubgroup ↔ SqEquiv (u : ℚ) 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(s : ℚ), s.ne_zero, by simp⟩
  · rintro ⟨s, hs, hsq⟩
    refine ⟨Units.mk0 s hs, ?_⟩
    ext
    simpa using hsq

lemma quotient_mk_eq_iff_sqEquiv {u v : ℚˣ} :
    (QuotientGroup.mk u : SqClass) = QuotientGroup.mk v ↔ SqEquiv (u : ℚ) (v : ℚ) := by
  rw [QuotientGroup.eq, sqSubgroup_mem_iff]
  constructor
  · rintro ⟨s, hs, hsq⟩
    refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
    have huv : (u⁻¹ * v : ℚ) = s ^ 2 := by simpa using hsq
    have hv : (v : ℚ) = (u : ℚ) * s ^ 2 := by
      calc
        (v : ℚ) = (u : ℚ) * ((u : ℚ)⁻¹ * (v : ℚ)) := by field_simp [u.ne_zero]
        _ = (u : ℚ) * s ^ 2 := by rw [← huv]; simp
    rw [hv]
    field_simp [hs]
  · rintro ⟨s, hs, hsq⟩
    refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
    have hsq' : (u : ℚ) = (v : ℚ) * s ^ 2 := hsq
    calc
      ((u⁻¹ * v : ℚˣ) : ℚ) = (u : ℚ)⁻¹ * (v : ℚ) := by simp
      _ = ((v : ℚ) * s ^ 2)⁻¹ * (v : ℚ) := by rw [hsq']
      _ = 1 * (s⁻¹) ^ 2 := by field_simp [v.ne_zero, hs]

end SquareClass

section CurveEn

/-- Congruent-number elliptic curve `E_n : y^2 = x^3 - n^2 * x` over `ℚ`. -/
def En (n : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -n ^ 2
  a₆ := 0

/-- Discriminant of `E_n`: `Δ(E_n) = 64 * n^6`. -/
theorem En_discriminant (n : ℚ) : (En n).Δ = 64 * n ^ 6 := by
  simp [En, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `E_n` is smooth over `ℚ` whenever `n ≠ 0`. -/
theorem En_disc_ne_zero {n : ℚ} (hn : n ≠ 0) : (En n).Δ ≠ 0 := by
  rw [En_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hn)

lemma En_equation_iff (n x y : ℚ) :
    (En n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [En, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

lemma En_nonsingular_of_eq {n x y : ℚ} (hn : n ≠ 0)
    (heq : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    (En n).toAffine.Nonsingular x y := by
  have hΔ : (En n).toAffine.Δ ≠ 0 := by simpa [En] using En_disc_ne_zero hn
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((En_equation_iff n x y).mpr heq)

/-- The 2-descent map `α : E_n(ℚ) → ℚ` representing `E_n(ℚ) → ℚˣ / (ℚˣ)²`:
`0 ↦ 1`, `(0, 0) ↦ -1`, `(x, y) ↦ x` (`x ≠ 0`). -/
def alpha (n : ℚ) : (En n).toAffine.Point → ℚ
  | .zero => 1
  | .some x _ _ => if x = 0 then -1 else x

@[simp]
lemma alpha_zero (n : ℚ) : alpha n 0 = 1 := rfl

lemma alpha_some_zero (n y : ℚ) (h : (En n).toAffine.Nonsingular 0 y) :
    alpha n (.some 0 y h) = -1 := by
  simp [alpha]

lemma alpha_some_ne_zero {n x y : ℚ} (hx : x ≠ 0) (h : (En n).toAffine.Nonsingular x y) :
    alpha n (.some x y h) = x := by
  simp [alpha, hx]

lemma alpha_ne_zero (n : ℚ) (P : (En n).toAffine.Point) : alpha n P ≠ 0 := by
  rcases P with _ | ⟨x, y, _⟩
  · simp [alpha]
  · by_cases hx : x = 0
    · simp [alpha, hx]
    · simp [alpha, hx]

lemma alpha_neg (n : ℚ) (P : (En n).toAffine.Point) : alpha n (-P) = alpha n P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp [WeierstrassCurve.Affine.Point.neg_some, alpha]

end CurveEn

section AlgebraicIdentities

private lemma vieta_addX_identity {n x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) :
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 - x₁ - x₂
    let nu := y₁ - lam * x₁
    x₁ * x₂ * x₃ = nu ^ 2 := by
  intro lam x₃ nu
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  dsimp only [nu, x₃, lam]
  field_simp [hdiff]
  linear_combination x₂ * (x₁ - x₂) * h1 - x₁ * (x₁ - x₂) * h2

private lemma nu_zero_of_addX_zero {n x₁ y₁ x₂ y₂ : ℚ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hx : x₁ ≠ x₂) (h1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂)
    (hx₃ : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = 0) :
    x₁ * x₂ = -n ^ 2 := by
  have hvieta := vieta_addX_identity hx h1 h2
  dsimp only at hvieta
  rw [hx₃, mul_zero] at hvieta
  have hnu : y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁ = 0 := sq_eq_zero_iff.mp hvieta.symm
  have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hcross : x₁ * y₂ = x₂ * y₁ := by
    field_simp [hdiff] at hnu
    linarith
  have hsq : x₁ ^ 2 * y₂ ^ 2 = x₂ ^ 2 * y₁ ^ 2 := by
    calc
      x₁ ^ 2 * y₂ ^ 2 = (x₁ * y₂) ^ 2 := by ring
      _ = (x₂ * y₁) ^ 2 := by rw [hcross]
      _ = x₂ ^ 2 * y₁ ^ 2 := by ring
  rw [h1, h2] at hsq
  have hfac : x₁ * x₂ * (x₁ - x₂) * (x₁ * x₂ + n ^ 2) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp hfac with h_prod | hsum
  · rcases mul_eq_zero.mp h_prod with h12 | hdiff0
    · rcases mul_eq_zero.mp h12 with rfl | rfl <;> contradiction
    · exact absurd hdiff0 hdiff
  · linarith

private lemma doubleX_eq_sq {n x y : ℚ} (hy : y ≠ 0) (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    doubleX n x y = ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 := by
  simp only [doubleX, doubleLam]
  field_simp [hy]
  rw [hcurve]
  ring

private lemma addX_from_zero {n x₂ y₂ : ℚ} (hx₂ : x₂ ≠ 0)
    (h2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂) :
    (En n).toAffine.addX 0 x₂ ((En n).toAffine.slope 0 x₂ 0 y₂) = -n ^ 2 / x₂ := by
  have hx : (0 : ℚ) ≠ x₂ := hx₂.symm
  simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, hx]
  field_simp [hx₂]
  rw [h2]
  ring

private lemma addX_eq_formula {n x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ ≠ x₂) :
    (En n).toAffine.addX x₁ x₂ ((En n).toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
  simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, hx]

end AlgebraicIdentities

section Homomorphism

private lemma alpha_add_self_of_Y_ne {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ (En n).toAffine.negY x y)
    (h : (En n).toAffine.Nonsingular x y) :
    SqEquiv (alpha n (.some x y h + .some x y h)) (alpha n (.some x y h) * alpha n (.some x y h)) := by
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
    field_simp [hy0]
    ring
  have hx3_sq : doubleX n x y = ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 := doubleX_eq_sq hy0 hcurve
  have hnum0 : x ^ 2 + n ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hn)).ne'
  have hx3_ne0 : doubleX n x y ≠ 0 := by
    rw [hx3_sq]
    exact pow_ne_zero 2 (div_ne_zero hnum0 (mul_ne_zero two_ne_zero hy0))
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy, alpha_some_ne_zero (haddX ▸ hx3_ne0)]
  rw [haddX, hx3_sq]
  have ha0 : alpha n (.some x y h) ≠ 0 := alpha_ne_zero n _
  have hs0 : (x ^ 2 + n ^ 2) / (2 * y) / alpha n (.some x y h) ≠ 0 :=
    div_ne_zero (div_ne_zero hnum0 (mul_ne_zero two_ne_zero hy0)) ha0
  refine ⟨(x ^ 2 + n ^ 2) / (2 * y) / alpha n (.some x y h), hs0, ?_⟩
  field_simp [ha0]

private lemma alpha_add_from_zero {n x₂ y₂ : ℚ} (hn : n ≠ 0) (hx₂ : x₂ ≠ 0)
    (h1 : (En n).toAffine.Nonsingular 0 0) (h2 : (En n).toAffine.Nonsingular x₂ y₂) :
    SqEquiv (alpha n (.some 0 0 h1 + .some x₂ y₂ h2))
      (alpha n (.some 0 0 h1) * alpha n (.some x₂ y₂ h2)) := by
  have hx : (0 : ℚ) ≠ x₂ := hx₂.symm
  have hcurve2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂ := (En_equation_iff n x₂ y₂).mp h2.1
  have haddX := addX_from_zero hx₂ hcurve2
  have hx3_ne0 : (En n).toAffine.addX 0 x₂ ((En n).toAffine.slope 0 x₂ 0 y₂) ≠ 0 := by
    rw [haddX]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hn)) hx₂
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, alpha_some_ne_zero hx3_ne0,
      alpha_some_zero, alpha_some_ne_zero hx₂, haddX]
  refine ⟨n / x₂, div_ne_zero hn hx₂, ?_⟩
  field_simp [hx₂]

private lemma alpha_add_of_X_ne_nonzero {n x₁ y₁ x₂ y₂ : ℚ} (hn : n ≠ 0)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx : x₁ ≠ x₂)
    (h1 : (En n).toAffine.Nonsingular x₁ y₁) (h2 : (En n).toAffine.Nonsingular x₂ y₂) :
    SqEquiv (alpha n (.some x₁ y₁ h1 + .some x₂ y₂ h2))
      (alpha n (.some x₁ y₁ h1) * alpha n (.some x₂ y₂ h2)) := by
  have hcurve1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h1.1
  have hcurve2 : y₂ ^ 2 = x₂ ^ 3 - n ^ 2 * x₂ := (En_equation_iff n x₂ y₂).mp h2.1
  have haddX_eq : (En n).toAffine.addX x₁ x₂ ((En n).toAffine.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := addX_eq_formula hx
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, alpha_some_ne_zero hx₁, alpha_some_ne_zero hx₂]
  simp only [alpha, haddX_eq]
  set x₃ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  by_cases hx₃ : x₃ = 0
  · simp only [hx₃, ↓reduceIte]
    have hprod : x₁ * x₂ = -n ^ 2 :=
      nu_zero_of_addX_zero hx₁ hx₂ hx hcurve1 hcurve2 hx₃
    rw [hprod]
    refine ⟨1 / n, one_div_ne_zero hn, ?_⟩
    field_simp [hn]
  · simp only [hx₃, ↓reduceIte]
    have hvieta := vieta_addX_identity hx hcurve1 hcurve2
    dsimp only at hvieta
    change x₁ * x₂ * x₃ = (y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁) ^ 2 at hvieta
    set nu := y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁
    have hnu0 : nu ≠ 0 := by
      intro hnu
      apply mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃
      rw [hvieta, hnu]
      ring
    have h12 : x₁ * x₂ ≠ 0 := mul_ne_zero hx₁ hx₂
    refine ⟨nu / (x₁ * x₂), div_ne_zero hnu0 h12, ?_⟩
    calc
      x₃ = (x₁ * x₂ * x₃) / (x₁ * x₂) := by field_simp [h12]
      _ = nu ^ 2 / (x₁ * x₂) := by rw [hvieta]
      _ = (x₁ * x₂) * (nu / (x₁ * x₂)) ^ 2 := by field_simp [h12]

/-- **Main 2-descent theorem**: for any `n ≠ 0` and any rational points `P, Q` on `E_n`,
`α(P + Q) ≡ α(P) * α(Q) (mod (ℚˣ)²)`. -/
theorem alpha_add_sq_equiv {n : ℚ} (hn : n ≠ 0) (P Q : (En n).toAffine.Point) :
    SqEquiv (alpha n (P + Q)) (alpha n P * alpha n Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change SqEquiv (alpha n (0 + Q)) (alpha n 0 * alpha n Q)
    rw [zero_add, alpha_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change SqEquiv (alpha n (.some x₁ y₁ h₁ + 0)) (alpha n (.some x₁ y₁ h₁) * alpha n 0)
    rw [add_zero, alpha_zero, mul_one]
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = (En n).toAffine.negY x₁ y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy, alpha_zero]
      have hy_eq : y₁ = -y₂ := by
        simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy
      have hα : alpha n (.some x₁ y₁ h₁) = alpha n (.some x₁ y₂ h₂) := by simp [alpha]
      rw [hα]
      have ha0 : alpha n (.some x₁ y₂ h₂) ≠ 0 := alpha_ne_zero n _
      refine ⟨(alpha n (.some x₁ y₂ h₂))⁻¹, inv_ne_zero ha0, ?_⟩
      field_simp [ha0]
    · have hy_eq : y₁ = y₂ := by
        have e1 : y₁ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₁).mp h₁.1
        have e2 : y₂ ^ 2 = x₁ ^ 3 - n ^ 2 * x₁ := (En_equation_iff n x₁ y₂).mp h₂.1
        have hsq : y₁ ^ 2 = y₂ ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
        · rfl
        · exfalso
          apply hy
          simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg
      subst hy_eq
      exact alpha_add_self_of_Y_ne hn hy h₁
  · by_cases hx₁ : x₁ = 0
    · subst hx₁
      have hy₁ : y₁ = 0 := by
        have e1 : y₁ ^ 2 = 0 := by simpa using (En_equation_iff n 0 y₁).mp h₁.1
        exact sq_eq_zero_iff.mp e1
      subst hy₁
      exact alpha_add_from_zero hn (Ne.symm hx) h₁ h₂
    · by_cases hx₂ : x₂ = 0
      · subst hx₂
        have hy₂ : y₂ = 0 := by
          have e2 : y₂ ^ 2 = 0 := by simpa using (En_equation_iff n 0 y₂).mp h₂.1
          exact sq_eq_zero_iff.mp e2
        subst hy₂
        rw [add_comm, mul_comm]
        exact alpha_add_from_zero hn hx₁ h₂ h₁
      · exact alpha_add_of_X_ne_nonzero hn hx₁ hx₂ hx h₁ h₂

/-- Packaged 2-descent group homomorphism `E_n(ℚ) →+ Additive (ℚˣ / (ℚˣ)²)`. -/
noncomputable def alphaHom {n : ℚ} (hn : n ≠ 0) :
    (En n).toAffine.Point →+ Additive SqClass where
  toFun P := Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha n P) (alpha_ne_zero n P)))
  map_zero' := by
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha n 0) (alpha_ne_zero n 0))) = 0
    have hu : Units.mk0 (alpha n 0) (alpha_ne_zero n 0) = 1 := by
      ext
      simp
    rw [hu, QuotientGroup.mk_one]
    rfl
  map_add' P Q := by
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [quotient_mk_eq_iff_sqEquiv]
    simpa using alpha_add_sq_equiv hn P Q

end Homomorphism

section ConcreteE65

lemma E65_P1_nonsingular : (En 65).toAffine.Nonsingular (-25) 300 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

lemma E65_P2_nonsingular : (En 65).toAffine.Nonsingular (-16) 252 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

lemma E65_T1_nonsingular : (En 65).toAffine.Nonsingular 65 0 :=
  En_nonsingular_of_eq (by norm_num) (by norm_num)

def E65_P1 : (En 65).toAffine.Point := .some (-25) 300 E65_P1_nonsingular
def E65_P2 : (En 65).toAffine.Point := .some (-16) 252 E65_P2_nonsingular
def E65_T1 : (En 65).toAffine.Point := .some 65 0 E65_T1_nonsingular

/-- On `E_65`, `α(P1) = -25`, `α(P2) = -16`, and `α(P1 + P2) = 625 / 9`,
illustrating `(-1) * (-1) ≡ +1 (mod (ℚˣ)²)`. -/
theorem E65_P1_add_P2_alpha :
    alpha 65 (E65_P1 + E65_P2) = 625 / 9 ∧
    SqEquiv (alpha 65 (E65_P1 + E65_P2)) (alpha 65 E65_P1 * alpha 65 E65_P2) := by
  have hx : (-25 : ℚ) ≠ -16 := by norm_num
  have hadd : E65_P1 + E65_P2 =
      .some (625 / 9) (5500 / 27) (En_nonsingular_of_eq (by norm_num) (by norm_num)) := by
    rw [E65_P1, E65_P2, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
        WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;>
      simp [En, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
      norm_num
  constructor
  · rw [hadd, alpha_some_ne_zero (by norm_num)]
  · exact alpha_add_sq_equiv (by norm_num) E65_P1 E65_P2

/-- On `E_65`, adding `T1 = (65, 0)` gives `α(P1 + T1) = -260 / 9 ≡ (-25) * 65 (mod (ℚˣ)²)`. -/
theorem E65_P1_add_T1_alpha :
    alpha 65 (E65_P1 + E65_T1) = -260 / 9 ∧
    SqEquiv (alpha 65 (E65_P1 + E65_T1)) (alpha 65 E65_P1 * alpha 65 E65_T1) := by
  have hx : (-25 : ℚ) ≠ 65 := by norm_num
  have hadd : E65_P1 + E65_T1 =
      .some (-260 / 9) (-8450 / 27) (En_nonsingular_of_eq (by norm_num) (by norm_num)) := by
    rw [E65_P1, E65_T1, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
        WeierstrassCurve.Affine.Point.some.injEq]
    constructor <;>
      simp [En, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
      norm_num
  constructor
  · rw [hadd, alpha_some_ne_zero (by norm_num)]
  · exact alpha_add_sq_equiv (by norm_num) E65_P1 E65_T1

end ConcreteE65

end Bsd389a1
