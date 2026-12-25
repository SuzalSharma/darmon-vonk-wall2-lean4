import Mathlib.Tactic
import Bsd389a1.TwoDescentImage

/-!
# The Full Weak Mordell–Weil Theorem for Congruent-Number Curves `E_n`

Closing the exact 2-isogeny descent pipeline on `E_n : y^2 = x^3 - n^2 x`:
1. Exactness at `E_n`: `phiHatPoint` is a group homomorphism `phiHatHom : E'_n(ℚ) →+ E_n(ℚ)`
   and `ker(alphaHom) = im(phiHatHom)`.
2. Dual 2-descent map `alphaDualHom : E'_n(ℚ) →+ Additive SqClass`, its finite image
   inside `Q_S_2 (supportPrimes n)`, and exactness at `E'_n`: `ker(alphaDualHom) = im(phiPoint)`
   with `phiHatHom (phiPoint P) = P + P`.
3. **Weak Mordell–Weil Theorem** (`weak_mordell_weil`):
   `Finite ((En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ))` for every `n : ℤ` (`n ≠ 0`).
-/

namespace Bsd389a1

open WeierstrassCurve

section PhiHatHom

private lemma phiHatX_eq_of_curve {n X Y : ℚ} (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    phiHatX n X Y = (X ^ 2 + 4 * n ^ 2) / (4 * X) := by
  simp only [phiHatX]
  field_simp [hX]
  rw [hcurve]
  ring

private lemma pow_reduce_of_sq {a b : ℚ} (h : a ^ 2 = b) :
    a ^ 8 = b ^ 4 ∧ a ^ 7 = a * b ^ 3 ∧ a ^ 6 = b ^ 3 ∧ a ^ 5 = a * b ^ 2 ∧
      a ^ 4 = b ^ 2 ∧ a ^ 3 = a * b ∧ a ^ 2 = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h⟩
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [← h]; ring

private lemma phiHatPoint_neg {n : ℚ} (hn : n ≠ 0) (Q : (EnDual n).toAffine.Point) :
    phiHatPoint hn (-Q) = -(phiHatPoint hn Q) := by
  rcases Q with _ | ⟨X, Y, h⟩
  · change phiHatPoint hn (-0) = -(phiHatPoint hn 0)
    simp [phiHatPoint]
  · by_cases hX : X = 0
    · simp [WeierstrassCurve.Affine.Point.neg_some, phiHatPoint, hX]
    · have hYneg : (EnDual n).toAffine.negY X Y = -Y := by
        simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp h.1
      simp only [WeierstrassCurve.Affine.Point.neg_some, hYneg, phiHatPoint, hX, ↓reduceDIte,
                 WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨by simp [phiHatX], ?_⟩
      have hnegY : (En n).toAffine.negY (phiHatX n X Y) (phiHatY n X Y) = -phiHatY n X Y := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [hnegY]
      simp [phiHatY]
      ring

private lemma addX_dual_from_zero {n X Y : ℚ} (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    (EnDual n).toAffine.addX 0 X ((EnDual n).toAffine.slope 0 X 0 Y) = 4 * n ^ 2 / X := by
  have hx : (0 : ℚ) ≠ X := hX.symm
  simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, hx]
  field_simp [hX]
  rw [hcurve]
  ring

private lemma addY_dual_from_zero {n X Y : ℚ} (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    (EnDual n).toAffine.addY 0 X 0 ((EnDual n).toAffine.slope 0 X 0 Y) = -4 * n ^ 2 * Y / X ^ 2 := by
  have hx : (0 : ℚ) ≠ X := hX.symm
  have haddX := addX_dual_from_zero hX hcurve
  simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, hx]
  field_simp [hX]
  rw [hcurve]
  ring

private lemma phiHatPoint_add_from_zero {n X Y : ℚ} (hn : n ≠ 0) (hX : X ≠ 0)
    (h0 : (EnDual n).toAffine.Nonsingular 0 0) (hQ : (EnDual n).toAffine.Nonsingular X Y) :
    phiHatPoint hn (.some 0 0 h0 + .some X Y hQ) = phiHatPoint hn (.some X Y hQ) := by
  have hx : (0 : ℚ) ≠ X := hX.symm
  have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp hQ.1
  have haddX := addX_dual_from_zero hX hcurve
  have haddY := addY_dual_from_zero hX hcurve
  have hX3 : 4 * n ^ 2 / X ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)) hX
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [phiHatPoint, haddX, haddY, hX, hX3, ↓reduceDIte,
             WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · simp only [phiHatX]
    field_simp [hX, hn]
  · simp only [phiHatY]
    field_simp [hX, hn]
    ring

private lemma vieta_dual_addX_identity {n X₁ Y₁ X₂ Y₂ : ℚ} (hX : X₁ ≠ X₂)
    (h1 : Y₁ ^ 2 = X₁ ^ 3 + 4 * n ^ 2 * X₁) (h2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂) :
    let lam' := (Y₁ - Y₂) / (X₁ - X₂)
    let X₃ := lam' ^ 2 - X₁ - X₂
    let nu := Y₁ - lam' * X₁
    X₁ * X₂ * X₃ = nu ^ 2 := by
  intro lam' X₃ nu
  have hdiff : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
  dsimp only [nu, X₃, lam']
  field_simp [hdiff]
  linear_combination X₂ * (X₁ - X₂) * h1 - X₁ * (X₁ - X₂) * h2

private lemma nu_zero_dual_of_addX_zero {n X₁ Y₁ X₂ Y₂ : ℚ} (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0)
    (hX : X₁ ≠ X₂) (h1 : Y₁ ^ 2 = X₁ ^ 3 + 4 * n ^ 2 * X₁) (h2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂)
    (hX₃ : ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - X₁ - X₂ = 0) :
    X₁ * X₂ = 4 * n ^ 2 := by
  have hvieta := vieta_dual_addX_identity hX h1 h2
  dsimp only at hvieta
  rw [hX₃, mul_zero] at hvieta
  have hnu : Y₁ - (Y₁ - Y₂) / (X₁ - X₂) * X₁ = 0 := sq_eq_zero_iff.mp hvieta.symm
  have hdiff : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
  have hcross : X₁ * Y₂ = X₂ * Y₁ := by
    field_simp [hdiff] at hnu
    linarith
  have hsq : X₁ ^ 2 * Y₂ ^ 2 = X₂ ^ 2 * Y₁ ^ 2 := by
    calc
      X₁ ^ 2 * Y₂ ^ 2 = (X₁ * Y₂) ^ 2 := by ring
      _ = (X₂ * Y₁) ^ 2 := by rw [hcross]
      _ = X₂ ^ 2 * Y₁ ^ 2 := by ring
  rw [h1, h2] at hsq
  have hfac : X₁ * X₂ * (X₁ - X₂) * (X₁ * X₂ - 4 * n ^ 2) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp hfac with h_prod | hsub
  · rcases mul_eq_zero.mp h_prod with h12 | hdiff0
    · rcases mul_eq_zero.mp h12 with rfl | rfl <;> contradiction
    · exact absurd hdiff0 hdiff
  · linarith

private lemma double_dual_X_eq_zero_of_sq {n X Y : ℚ} (_hX : X ≠ 0) (hY : Y ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hsq : X ^ 2 = 4 * n ^ 2) :
    (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) = 0 := by
  have hy' : Y ≠ -Y := by intro h; apply hY; linarith
  simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope, hy']
  field_simp [hY]
  have hX4 : X ^ 4 = (4 * n ^ 2) ^ 2 := by rw [← hsq]; ring
  rw [hcurve]
  ring_nf
  rw [hX4, hsq]
  ring

private lemma phiHat_double_coords {n X Y : ℚ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) (hsq : X ^ 2 ≠ 4 * n ^ 2) :
    let lam' := (3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)
    let X₃ := lam' ^ 2 - 2 * X
    let Y₃ := lam' * (X - X₃) - Y
    let x := phiHatX n X Y
    let y := phiHatY n X Y
    let lam := (3 * x ^ 2 - n ^ 2) / (2 * y)
    let x₃ := lam ^ 2 - 2 * x
    let y₃ := lam * (x - x₃) - y
    phiHatX n X₃ Y₃ = x₃ ∧ phiHatY n X₃ Y₃ = y₃ := by
  intro lam' X₃ Y₃ x y lam x₃ y₃
  have hy0 : y ≠ 0 := by
    simp only [y, phiHatY]
    exact div_ne_zero (mul_ne_zero hY (sub_ne_zero.mpr hsq))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
  have hX₃ : X₃ ≠ 0 := by
    dsimp only [X₃, lam']
    intro h0
    have hnum : (3 * X ^ 2 + 4 * n ^ 2) ^ 2 - 8 * X * Y ^ 2 = 0 := by
      field_simp [hY] at h0; linarith
    rw [hcurve] at hnum
    have hfac : (X ^ 2 - 4 * n ^ 2) ^ 2 = 0 := by linear_combination hnum
    exact hsq (sub_eq_zero.mp (sq_eq_zero_iff.mp hfac))
  have hX₃_simp : X₃ = (X ^ 2 - 4 * n ^ 2) ^ 2 / (4 * Y ^ 2) := by
    dsimp only [X₃, lam']
    field_simp [hY]
    rw [hcurve]
    ring
  obtain ⟨hY8, hY7, hY6, hY5, hY4, hY3, hY2⟩ := pow_reduce_of_sq hcurve
  have hcurve3 : Y₃ ^ 2 = X₃ ^ 3 + 4 * n ^ 2 * X₃ := by
    dsimp only [Y₃, X₃, lam']
    field_simp [hY]
    ring_nf
    simp only [hY8, hY6, hY4, hY2]
    ring
  have hX_poly : phiHatX n X₃ Y₃ = (X₃ ^ 2 + 4 * n ^ 2) / (4 * X₃) :=
    phiHatX_eq_of_curve hX₃ hcurve3
  have hsub : X ^ 2 - 4 * n ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hy_eq : 2 * y = Y * (X ^ 2 - 4 * n ^ 2) / (4 * X ^ 2) := by
    simp only [y, phiHatY]
    field_simp [hX]
    ring
  constructor
  · rw [hX_poly, hX₃_simp]
    dsimp only [x₃, lam, x]
    rw [show 2 * y = Y * (X ^ 2 - 4 * n ^ 2) / (4 * X ^ 2) from hy_eq]
    simp only [phiHatX]
    field_simp [hX, hY, hsub]
    ring_nf
    simp only [hY8, hY4]
    ring
  · dsimp only [Y₃, y₃, x₃, lam, x, y, lam']
    rw [hX₃_simp, show 2 * y = Y * (X ^ 2 - 4 * n ^ 2) / (4 * X ^ 2) from hy_eq]
    simp only [phiHatX, phiHatY]
    field_simp [hX, hY, hsub]
    ring_nf
    have hY12 : Y ^ 12 = (X ^ 3 + 4 * n ^ 2 * X) ^ 6 := by
      rw [show Y ^ 12 = (Y ^ 2) ^ 6 by ring, hcurve]
    simp only [hY12, hY8, hY6, hY4, hY2]
    ring

private lemma phiHatPoint_add_self {n : ℚ} (hn : n ≠ 0) (X Y : ℚ)
    (h : (EnDual n).toAffine.Nonsingular X Y) (hX : X ≠ 0) :
    phiHatPoint hn (.some X Y h + .some X Y h) =
      phiHatPoint hn (.some X Y h) + phiHatPoint hn (.some X Y h) := by
  have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp h.1
  have hY : Y ≠ 0 := EnDual_Y_ne_zero hn hX hcurve
  have hy_dual : Y ≠ (EnDual n).toAffine.negY X Y := by
    simp only [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
    intro h0; apply hY; linarith
  have haddX_dual : (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) =
      ((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) ^ 2 - 2 * X := by
    have hy' : Y ≠ -Y := by intro h0; apply hY; linarith
    simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hy']
    field_simp [hY]; ring
  have haddY_dual : (EnDual n).toAffine.addY X X Y ((EnDual n).toAffine.slope X X Y Y) =
      ((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) *
        (X - (((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) ^ 2 - 2 * X)) - Y := by
    have hy' : Y ≠ -Y := by intro h0; apply hY; linarith
    simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
          WeierstrassCurve.Affine.negY, hy']
    field_simp [hY]; ring
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_dual]
  by_cases hsq : X ^ 2 = 4 * n ^ 2
  · have hX3_0 : (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) = 0 :=
      double_dual_X_eq_zero_of_sq hX hY hcurve hsq
    have hphiY0 : phiHatY n X Y = 0 := by simp [phiHatY, hsq]
    have hphi_neg : phiHatY n X Y = (En n).toAffine.negY (phiHatX n X Y) (phiHatY n X Y) := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hphiY0]
    simp only [phiHatPoint, hX, hX3_0, ↓reduceDIte]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hphi_neg]
  · have hX3_ne0 : ((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) ^ 2 - 2 * X ≠ 0 := by
      intro h0
      have hnum : (3 * X ^ 2 + 4 * n ^ 2) ^ 2 - 8 * X * Y ^ 2 = 0 := by
        field_simp [hY] at h0; linarith
      rw [hcurve] at hnum
      have hfac : (X ^ 2 - 4 * n ^ 2) ^ 2 = 0 := by linear_combination hnum
      exact hsq (sub_eq_zero.mp (sq_eq_zero_iff.mp hfac))
    have hX3_dual_ne0 : (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) ≠ 0 := by
      rwa [haddX_dual]
    have hy_hat : phiHatY n X Y ≠ (En n).toAffine.negY (phiHatX n X Y) (phiHatY n X Y) := by
      simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, phiHatY]
      intro h0
      have hdiv0 : Y * (X ^ 2 - 4 * n ^ 2) / (8 * X ^ 2) = 0 := by linarith
      rcases div_eq_zero_iff.mp hdiv0 with hmul | hden
      · rcases mul_eq_zero.mp hmul with rfl | hsub
        · exact hY rfl
        · exact hsq (sub_eq_zero.mp hsub)
      · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hX) hden
    have hphiY_ne0 : phiHatY n X Y ≠ 0 := by
      intro h0; apply hy_hat
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, h0]
    simp only [phiHatPoint, hX, hX3_dual_ne0, ↓reduceDIte]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_hat,
        WeierstrassCurve.Affine.Point.some.injEq]
    have haddX_hat : (En n).toAffine.addX (phiHatX n X Y) (phiHatX n X Y)
        ((En n).toAffine.slope (phiHatX n X Y) (phiHatX n X Y) (phiHatY n X Y) (phiHatY n X Y)) =
        ((3 * (phiHatX n X Y) ^ 2 - n ^ 2) / (2 * phiHatY n X Y)) ^ 2 - 2 * phiHatX n X Y := by
      have hy' : phiHatY n X Y ≠ -phiHatY n X Y := by
        simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy_hat
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hy']
      field_simp [hphiY_ne0]; ring
    have haddY_hat : (En n).toAffine.addY (phiHatX n X Y) (phiHatX n X Y) (phiHatY n X Y)
        ((En n).toAffine.slope (phiHatX n X Y) (phiHatX n X Y) (phiHatY n X Y) (phiHatY n X Y)) =
        ((3 * (phiHatX n X Y) ^ 2 - n ^ 2) / (2 * phiHatY n X Y)) *
          (phiHatX n X Y - (((3 * (phiHatX n X Y) ^ 2 - n ^ 2) / (2 * phiHatY n X Y)) ^ 2 -
            2 * phiHatX n X Y)) - phiHatY n X Y := by
      have hy' : phiHatY n X Y ≠ -phiHatY n X Y := by
        simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy_hat
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
            WeierstrassCurve.Affine.negY, hy']
      field_simp [hphiY_ne0]; ring
    rw [haddX_dual, haddY_dual, haddX_hat, haddY_hat]
    exact phiHat_double_coords hX hY hcurve hsq

set_option linter.unusedSimpArgs false in
private lemma phiHat_add_coords {n X₁ Y₁ X₂ Y₂ : ℚ}
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) (hX : X₁ ≠ X₂) (hprod : X₁ * X₂ ≠ 4 * n ^ 2)
    (h1 : Y₁ ^ 2 = X₁ ^ 3 + 4 * n ^ 2 * X₁) (h2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂) :
    let lam' := (Y₁ - Y₂) / (X₁ - X₂)
    let X₃ := lam' ^ 2 - X₁ - X₂
    let Y₃ := lam' * (X₁ - X₃) - Y₁
    let x₁ := phiHatX n X₁ Y₁
    let y₁ := phiHatY n X₁ Y₁
    let x₂ := phiHatX n X₂ Y₂
    let y₂ := phiHatY n X₂ Y₂
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 - x₁ - x₂
    let y₃ := lam * (x₁ - x₃) - y₁
    X₃ ≠ 0 ∧ x₁ ≠ x₂ ∧ phiHatX n X₃ Y₃ = x₃ ∧ phiHatY n X₃ Y₃ = y₃ := by
  intro lam' X₃ Y₃ x₁ y₁ x₂ y₂ lam x₃ y₃
  have hx1_eq : x₁ = (X₁ ^ 2 + 4 * n ^ 2) / (4 * X₁) := phiHatX_eq_of_curve hX₁ h1
  have hx2_eq : x₂ = (X₂ ^ 2 + 4 * n ^ 2) / (4 * X₂) := phiHatX_eq_of_curve hX₂ h2
  have hx12 : x₁ ≠ x₂ := by
    rw [hx1_eq, hx2_eq]
    intro heq
    have hmul : (X₁ ^ 2 + 4 * n ^ 2) * (4 * X₂) = (X₂ ^ 2 + 4 * n ^ 2) * (4 * X₁) := by
      field_simp [hX₁, hX₂] at heq; linarith
    have hfac : 4 * (X₁ - X₂) * (X₁ * X₂ - 4 * n ^ 2) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h4d | hp
    · rcases mul_eq_zero.mp h4d with h4 | hd
      · norm_num at h4
      · exact hX (sub_eq_zero.mp hd)
    · exact hprod (sub_eq_zero.mp hp)
  have hX₃ : X₃ ≠ 0 := by
    intro h0
    exact hprod (nu_zero_dual_of_addX_zero hX₁ hX₂ hX h1 h2 h0)
  obtain ⟨hY1_8, hY1_7, hY1_6, hY1_5, hY1_4, hY1_3, hY1_2⟩ := pow_reduce_of_sq h1
  obtain ⟨hY2_8, hY2_7, hY2_6, hY2_5, hY2_4, hY2_3, hY2_2⟩ := pow_reduce_of_sq h2
  have hcurve3 : Y₃ ^ 2 = X₃ ^ 3 + 4 * n ^ 2 * X₃ := by
    dsimp only [Y₃, X₃, lam']
    have hdiff : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
    field_simp [hdiff]
    ring_nf
    simp only [hY1_8, hY1_7, hY1_6, hY1_5, hY1_4, hY1_3, hY1_2,
               hY2_8, hY2_7, hY2_6, hY2_5, hY2_4, hY2_3, hY2_2]
    ring
  have hX_poly : phiHatX n X₃ Y₃ = (X₃ ^ 2 + 4 * n ^ 2) / (4 * X₃) :=
    phiHatX_eq_of_curve hX₃ hcurve3
  have hdiff : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
  have hprod_ne : X₁ * X₂ - 4 * n ^ 2 ≠ 0 := sub_ne_zero.mpr hprod
  have hxdiff_eq : x₁ - x₂ = (X₁ - X₂) * (X₁ * X₂ - 4 * n ^ 2) / (4 * X₁ * X₂) := by
    rw [hx1_eq, hx2_eq]
    field_simp [hX₁, hX₂]
    ring
  obtain ⟨X₃v, hX₃v⟩ : ∃ v : ℚ, v = X₃ := ⟨X₃, rfl⟩
  have hX₃v_ne0 : X₃v ≠ 0 := hX₃v ▸ hX₃
  have hX3_lin : X₃ = ((X₁ + X₂) * (X₁ * X₂ + 4 * n ^ 2) - 2 * Y₁ * Y₂) / (X₁ - X₂) ^ 2 := by
    dsimp only [X₃, lam']
    field_simp [hdiff]
    ring_nf
    simp only [h1, h2]
    ring
  have hx3_eq : phiHatX n X₃ Y₃ = x₃ := by
    rw [hX_poly, ← hX₃v]
    dsimp only [x₃, lam]
    rw [hxdiff_eq, hx1_eq, hx2_eq]
    dsimp only [y₁, y₂, phiHatY]
    field_simp [hX₁, hX₂, hdiff, hprod_ne, hX₃v_ne0]
    rw [hX₃v]
    dsimp only [X₃, lam']
    field_simp [hdiff]
    ring_nf
    simp only [hY1_8, hY1_7, hY1_6, hY1_5, hY1_4, hY1_3, hY1_2,
               hY2_8, hY2_7, hY2_6, hY2_5, hY2_4, hY2_3, hY2_2]
    ring
  have hx3_val : x₃ = (X₃v ^ 2 + 4 * n ^ 2) / (4 * X₃v) := by
    rw [← hx3_eq, hX_poly, ← hX₃v]
  refine ⟨hX₃, hx12, hx3_eq, ?_⟩
  dsimp only [y₃]
  rw [hx3_val]
  dsimp only [Y₃, lam]
  rw [← hX₃v, hxdiff_eq, hx1_eq]
  dsimp only [y₁, y₂, phiHatY]
  field_simp [hX₁, hX₂, hdiff, hprod_ne, hX₃v_ne0]
  rw [hX₃v, hX3_lin]
  dsimp only [lam']
  field_simp [hdiff]
  ring_nf
  simp only [hY1_8, hY1_7, hY1_6, hY1_5, hY1_4, hY1_3, hY1_2,
             hY2_8, hY2_7, hY2_6, hY2_5, hY2_4, hY2_3, hY2_2]
  ring

private lemma phiHatPoint_add_of_X_ne {n : ℚ} (hn : n ≠ 0) (X₁ Y₁ X₂ Y₂ : ℚ)
    (h1 : (EnDual n).toAffine.Nonsingular X₁ Y₁) (h2 : (EnDual n).toAffine.Nonsingular X₂ Y₂)
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) (hX : X₁ ≠ X₂) :
    phiHatPoint hn (.some X₁ Y₁ h1 + .some X₂ Y₂ h2) =
      phiHatPoint hn (.some X₁ Y₁ h1) + phiHatPoint hn (.some X₂ Y₂ h2) := by
  have hcurve1 : Y₁ ^ 2 = X₁ ^ 3 + 4 * n ^ 2 * X₁ := (EnDual_equation_iff n X₁ Y₁).mp h1.1
  have hcurve2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂ := (EnDual_equation_iff n X₂ Y₂).mp h2.1
  by_cases hprod : X₁ * X₂ = 4 * n ^ 2
  · have hT0 : (EnDual n).toAffine.Nonsingular 0 0 := EnDual_nonsingular_of_eq hn (by norm_num)
    let T0 : (EnDual n).toAffine.Point := .some 0 0 hT0
    have hX2_eq : X₂ = 4 * n ^ 2 / X₁ := by field_simp [hX₁]; linarith
    have hY2_sq : Y₂ ^ 2 = (-4 * n ^ 2 * Y₁ / X₁ ^ 2) ^ 2 := by
      rw [hcurve2, hX2_eq]
      field_simp [hX₁]
      rw [hcurve1]
      ring
    have hsum_X : (EnDual n).toAffine.addX 0 X₁ ((EnDual n).toAffine.slope 0 X₁ 0 Y₁) = X₂ := by
      rw [addX_dual_from_zero hX₁ hcurve1, hX2_eq]
    have hsum_Y : (EnDual n).toAffine.addY 0 X₁ 0 ((EnDual n).toAffine.slope 0 X₁ 0 Y₁) =
        -4 * n ^ 2 * Y₁ / X₁ ^ 2 := addY_dual_from_zero hX₁ hcurve1
    have hTQ : T0 + .some X₁ Y₁ h1 = .some X₂ (-4 * n ^ 2 * Y₁ / X₁ ^ 2)
        (EnDual_nonsingular_of_eq hn (by rw [← hY2_sq]; exact hcurve2)) := by
      rw [show T0 = .some 0 0 hT0 from rfl,
          WeierstrassCurve.Affine.Point.add_of_X_ne hX₁.symm,
          WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hsum_X, hsum_Y⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY2_sq with hY_pos | hY_neg
    · have hQ2 : .some X₂ Y₂ h2 = T0 + .some X₁ Y₁ h1 := by
        rw [hTQ, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, hY_pos⟩
      have h2T : T0 + T0 = 0 := by
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [hQ2]
      calc
        phiHatPoint hn (.some X₁ Y₁ h1 + (T0 + .some X₁ Y₁ h1))
            = phiHatPoint hn (T0 + (.some X₁ Y₁ h1 + .some X₁ Y₁ h1)) := by abel_nf
        _ = phiHatPoint hn (.some X₁ Y₁ h1 + .some X₁ Y₁ h1) := by
            rcases h2Q : (.some X₁ Y₁ h1 + .some X₁ Y₁ h1 : (EnDual n).toAffine.Point) with
              _ | ⟨Xa, Ya, ha⟩
            · rw [← WeierstrassCurve.Affine.Point.zero_def] at h2Q
              rw [h2Q, add_zero]
              simp [T0, phiHatPoint]
            · by_cases hXa : Xa = 0
              · subst hXa
                have hYa : Ya = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Ya).mp ha.1)
                subst hYa
                have hT_eq : (Affine.Point.some 0 0 ha : (EnDual n).toAffine.Point) = T0 := rfl
                rw [h2Q, hT_eq, h2T]
                change phiHatPoint hn 0 = phiHatPoint hn T0
                simp [T0, phiHatPoint]
              · rw [h2Q]
                dsimp only [T0]
                exact phiHatPoint_add_from_zero hn hXa hT0 ha
        _ = phiHatPoint hn (.some X₁ Y₁ h1) + phiHatPoint hn (.some X₁ Y₁ h1) :=
            phiHatPoint_add_self hn X₁ Y₁ h1 hX₁
        _ = phiHatPoint hn (.some X₁ Y₁ h1) + phiHatPoint hn (T0 + .some X₁ Y₁ h1) := by
            rw [phiHatPoint_add_from_zero hn hX₁ hT0 h1]
    · have hQ2 : .some X₂ Y₂ h2 = -(T0 + .some X₁ Y₁ h1) := by
        rw [hTQ, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨rfl, ?_⟩
        simp only [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
        linarith
      have h2T : T0 + T0 = 0 := by
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [hQ2]
      have hsum : .some X₁ Y₁ h1 + -(T0 + .some X₁ Y₁ h1) = T0 := by
        calc
          .some X₁ Y₁ h1 + -(T0 + .some X₁ Y₁ h1) = -T0 := by abel
          _ = T0 := by
              have : -T0 = T0 := by
                rw [neg_eq_iff_add_eq_zero]; exact h2T
              exact this
      rw [hsum, phiHatPoint_neg, phiHatPoint_add_from_zero hn hX₁ hT0 h1]
      simp [T0, phiHatPoint]
  · obtain ⟨hX₃, hx12, hfx, hfy⟩ := phiHat_add_coords hX₁ hX₂ hX hprod hcurve1 hcurve2
    have haddX_dual : (EnDual n).toAffine.addX X₁ X₂ ((EnDual n).toAffine.slope X₁ X₂ Y₁ Y₂) =
        ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - X₁ - X₂ := by
      simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hX]
    have haddY_dual : (EnDual n).toAffine.addY X₁ X₂ Y₁ ((EnDual n).toAffine.slope X₁ X₂ Y₁ Y₂) =
        ((Y₁ - Y₂) / (X₁ - X₂)) *
          (X₁ - (((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - X₁ - X₂)) - Y₁ := by
      simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
            WeierstrassCurve.Affine.negY, hX]
      ring
    have hX₃_dual : (EnDual n).toAffine.addX X₁ X₂ ((EnDual n).toAffine.slope X₁ X₂ Y₁ Y₂) ≠ 0 := by
      rwa [haddX_dual]
    have haddX_hat : (En n).toAffine.addX (phiHatX n X₁ Y₁) (phiHatX n X₂ Y₂)
        ((En n).toAffine.slope (phiHatX n X₁ Y₁) (phiHatX n X₂ Y₂) (phiHatY n X₁ Y₁) (phiHatY n X₂ Y₂)) =
        ((phiHatY n X₁ Y₁ - phiHatY n X₂ Y₂) / (phiHatX n X₁ Y₁ - phiHatX n X₂ Y₂)) ^ 2 -
          phiHatX n X₁ Y₁ - phiHatX n X₂ Y₂ := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope, hx12]
    have haddY_hat : (En n).toAffine.addY (phiHatX n X₁ Y₁) (phiHatX n X₂ Y₂) (phiHatY n X₁ Y₁)
        ((En n).toAffine.slope (phiHatX n X₁ Y₁) (phiHatX n X₂ Y₂) (phiHatY n X₁ Y₁) (phiHatY n X₂ Y₂)) =
        ((phiHatY n X₁ Y₁ - phiHatY n X₂ Y₂) / (phiHatX n X₁ Y₁ - phiHatX n X₂ Y₂)) *
          (phiHatX n X₁ Y₁ - (((phiHatY n X₁ Y₁ - phiHatY n X₂ Y₂) /
            (phiHatX n X₁ Y₁ - phiHatX n X₂ Y₂)) ^ 2 -
            phiHatX n X₁ Y₁ - phiHatX n X₂ Y₂)) - phiHatY n X₁ Y₁ := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
            WeierstrassCurve.Affine.negY, hx12]
      ring
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX]
    simp only [phiHatPoint, hX₁, hX₂, hX₃_dual, ↓reduceDIte]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx12,
        WeierstrassCurve.Affine.Point.some.injEq]
    rw [haddX_dual, haddY_dual, haddX_hat, haddY_hat]
    exact ⟨hfx, hfy⟩

/-- `phiHatPoint` preserves point addition on `E'_n(ℚ) → E_n(ℚ)`. -/
theorem phiHatPoint_add {n : ℚ} (hn : n ≠ 0) (Q₁ Q₂ : (EnDual n).toAffine.Point) :
    phiHatPoint hn (Q₁ + Q₂) = phiHatPoint hn Q₁ + phiHatPoint hn Q₂ := by
  rcases Q₁ with _ | ⟨X₁, Y₁, h1⟩
  · change phiHatPoint hn (0 + Q₂) = phiHatPoint hn 0 + phiHatPoint hn Q₂
    simp [phiHatPoint]
  rcases Q₂ with _ | ⟨X₂, Y₂, h2⟩
  · change phiHatPoint hn (.some X₁ Y₁ h1 + 0) =
      phiHatPoint hn (.some X₁ Y₁ h1) + phiHatPoint hn 0
    simp [phiHatPoint]
  by_cases hX₁ : X₁ = 0
  · subst hX₁
    have hY₁ : Y₁ = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y₁).mp h1.1)
    subst hY₁
    by_cases hX₂ : X₂ = 0
    · subst hX₂
      have hY₂ : Y₂ = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y₂).mp h2.1)
      subst hY₂
      have hT : (.some 0 0 h1 + .some 0 0 h2 : (EnDual n).toAffine.Point) = 0 := by
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
        simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [hT]
      simp [phiHatPoint]
    · rw [phiHatPoint_add_from_zero hn hX₂ h1 h2]
      simp [phiHatPoint]
  · by_cases hX₂ : X₂ = 0
    · subst hX₂
      have hY₂ : Y₂ = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y₂).mp h2.1)
      subst hY₂
      rw [add_comm, phiHatPoint_add_from_zero hn hX₁ h2 h1, add_comm]
      simp [phiHatPoint]
    · by_cases hX : X₁ = X₂
      · subst hX
        by_cases hY : Y₁ = (EnDual n).toAffine.negY X₁ Y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hY]
          have hY_eq : Y₁ = -Y₂ := by
            simpa [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hY
          have hQ : (.some X₁ Y₁ h1 : (EnDual n).toAffine.Point) = -(.some X₁ Y₂ h2) := by
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨rfl, by simpa [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hY_eq⟩
          rw [hQ, phiHatPoint_neg hn]
          simp [phiHatPoint]
        · have hY_eq : Y₁ = Y₂ := by
            have e1 := (EnDual_equation_iff n X₁ Y₁).mp h1.1
            have e2 := (EnDual_equation_iff n X₁ Y₂).mp h2.1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
            · rfl
            · exfalso; apply hY
              simpa [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg
          subst hY_eq
          exact phiHatPoint_add_self hn X₁ Y₁ h1 hX₁
      · exact phiHatPoint_add_of_X_ne hn X₁ Y₁ X₂ Y₂ h1 h2 hX₁ hX₂ hX

/-- Group homomorphism `φ̂ : E'_n(ℚ) →+ E_n(ℚ)`. -/
def phiHatHom {n : ℚ} (hn : n ≠ 0) :
    (EnDual n).toAffine.Point →+ (En n).toAffine.Point where
  toFun := phiHatPoint hn
  map_zero' := rfl
  map_add' := phiHatPoint_add hn

end PhiHatHom

section ExactnessAtEn

private lemma ker_alphaHom_le_range_phiHatHom {n : ℚ} (hn : n ≠ 0)
    (P : (En n).toAffine.Point) (hP : P ∈ (alphaHom hn).ker) :
    ∃ Q : (EnDual n).toAffine.Point, phiHatHom hn Q = P := by
  rw [AddMonoidHom.mem_ker] at hP
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, rfl⟩
  · by_cases hx : x = 0
    · exfalso
      subst hx
      have hmk : QuotientGroup.mk (Units.mk0 (alpha n (.some 0 y hns)) (alpha_ne_zero n _)) =
          (1 : SqClass) := by
        exact Additive.ofMul.injective hP
      rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff, Units.val_mk0, alpha_some_zero] at hmk
      obtain ⟨s, _, hs⟩ := hmk
      nlinarith [sq_nonneg s]
    · have hmk : QuotientGroup.mk (Units.mk0 (alpha n (.some x y hns)) (alpha_ne_zero n _)) =
          (1 : SqClass) := Additive.ofMul.injective hP
      rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff, Units.val_mk0,
          alpha_some_ne_zero hx] at hmk
      obtain ⟨u, hu0, hxu⟩ := hmk
      have hxu' : x = u ^ 2 := by linarith
      have hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x := (En_equation_iff n x y).mp hns.1
      obtain ⟨t, ht⟩ : ∃ t : ℚ, t = y / u := ⟨y / u, rfl⟩
      have hyt : y = u * t := by rw [ht]; field_simp [hu0]
      have ht_sq : t ^ 2 = u ^ 4 - n ^ 2 := by
        rw [ht]
        field_simp [hu0]
        rw [hcurve, hxu']
        ring
      set X : ℚ := 2 * (u ^ 2 + t)
      set Y : ℚ := 2 * u * X
      have hX_ne0 : X ≠ 0 := by
        intro hX0
        have hprod : 2 * (u ^ 2 + t) * (2 * (u ^ 2 - t)) = 4 * n ^ 2 := by
          linear_combination -4 * ht_sq
        rw [show 2 * (u ^ 2 + t) = X from rfl, hX0] at hprod
        simp at hprod
        exact hn hprod
      have hdual : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := by
        dsimp only [Y, X]
        have ht3 : t ^ 3 = t * (u ^ 4 - n ^ 2) := by
          rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
        ring_nf
        rw [ht3, ht_sq]
        ring
      have hQ : (EnDual n).toAffine.Nonsingular X Y := EnDual_nonsingular_of_eq hn hdual
      refine ⟨.some X Y hQ, ?_⟩
      change phiHatPoint hn (.some X Y hQ) = .some x y hns
      simp only [phiHatPoint, hX_ne0, ↓reduceDIte, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · simp only [phiHatX, Y]
        field_simp [hX_ne0]
        linarith [hxu']
      · simp only [phiHatY, Y]
        have hdiff : X ^ 2 - 4 * n ^ 2 = 4 * X * t := by
          dsimp only [X]
          ring_nf
          rw [ht_sq]
          ring
        rw [hdiff]
        field_simp [hX_ne0]
        linarith [hyt]

/-- **Exactness at `E_n`**: `ker(alphaHom) = im(phiHatHom)`. -/
theorem ker_alphaHom_eq_range_phiHatHom {n : ℚ} (hn : n ≠ 0) :
    (alphaHom hn).ker = (phiHatHom hn).range := by
  ext P
  constructor
  · exact ker_alphaHom_le_range_phiHatHom hn P
  · rintro ⟨Q, rfl⟩
    exact phiHatPoint_mem_ker_alphaHom hn Q

end ExactnessAtEn

section DualDescent

/-- The dual 2-descent map `α' : E'_n(ℚ) → ℚ` representing `E'_n(ℚ) → ℚˣ / (ℚˣ)²`:
`0 ↦ 1`, `(0, 0) ↦ 1`, `(X, Y) ↦ X` (`X ≠ 0`). -/
def alphaDual (n : ℚ) : (EnDual n).toAffine.Point → ℚ
  | .zero => 1
  | .some X _ _ => if X = 0 then 1 else X

@[simp]
lemma alphaDual_zero (n : ℚ) : alphaDual n 0 = 1 := rfl

lemma alphaDual_some_zero (n Y : ℚ) (h : (EnDual n).toAffine.Nonsingular 0 Y) :
    alphaDual n (.some 0 Y h) = 1 := by
  simp [alphaDual]

lemma alphaDual_some_ne_zero {n X Y : ℚ} (hX : X ≠ 0)
    (h : (EnDual n).toAffine.Nonsingular X Y) :
    alphaDual n (.some X Y h) = X := by
  simp [alphaDual, hX]

lemma alphaDual_ne_zero (n : ℚ) (Q : (EnDual n).toAffine.Point) : alphaDual n Q ≠ 0 := by
  rcases Q with _ | ⟨X, Y, _⟩
  · simp [alphaDual]
  · by_cases hX : X = 0
    · simp [alphaDual, hX]
    · simp [alphaDual, hX]

private lemma doubleX_dual_eq_sq {n X Y : ℚ} (hY : Y ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    ((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) ^ 2 - 2 * X =
      ((X ^ 2 - 4 * n ^ 2) / (2 * Y)) ^ 2 := by
  field_simp [hY]
  rw [hcurve]
  ring

private lemma alphaDual_add_self_of_Y_ne {n X Y : ℚ} (_hn : n ≠ 0)
    (hY : Y ≠ (EnDual n).toAffine.negY X Y) (h : (EnDual n).toAffine.Nonsingular X Y) :
    SqEquiv (alphaDual n (.some X Y h + .some X Y h))
      (alphaDual n (.some X Y h) * alphaDual n (.some X Y h)) := by
  have hY0 : Y ≠ 0 := by
    intro h0; apply hY
    simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, h0]
  have hY' : Y ≠ -Y := by
    simpa [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hY
  have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp h.1
  have haddX : (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) =
      ((X ^ 2 - 4 * n ^ 2) / (2 * Y)) ^ 2 := by
    simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hY']
    calc
      ((3 * X ^ 2 + 4 * n ^ 2) / (Y + Y)) ^ 2 - X - X
          = ((3 * X ^ 2 + 4 * n ^ 2) / (2 * Y)) ^ 2 - 2 * X := by ring
      _ = ((X ^ 2 - 4 * n ^ 2) / (2 * Y)) ^ 2 := doubleX_dual_eq_sq hY0 hcurve
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY]
  have ha0 : alphaDual n (.some X Y h) ≠ 0 := alphaDual_ne_zero n _
  by_cases hX3 : (EnDual n).toAffine.addX X X ((EnDual n).toAffine.slope X X Y Y) = 0
  · simp only [alphaDual, hX3, ↓reduceIte]
    refine ⟨(alphaDual n (.some X Y h))⁻¹, inv_ne_zero ha0, ?_⟩
    dsimp only [alphaDual] at ha0 ⊢
    field_simp [ha0]
  · rw [alphaDual_some_ne_zero hX3, haddX]
    have hnum0 : (X ^ 2 - 4 * n ^ 2) / (2 * Y) ≠ 0 := by
      intro h0
      apply hX3
      rw [haddX, h0]
      ring
    refine ⟨((X ^ 2 - 4 * n ^ 2) / (2 * Y)) / alphaDual n (.some X Y h),
      div_ne_zero hnum0 ha0, ?_⟩
    field_simp [ha0]

private lemma alphaDual_add_from_zero {n X₂ Y₂ : ℚ} (hn : n ≠ 0) (hX₂ : X₂ ≠ 0)
    (h1 : (EnDual n).toAffine.Nonsingular 0 0) (h2 : (EnDual n).toAffine.Nonsingular X₂ Y₂) :
    SqEquiv (alphaDual n (.some 0 0 h1 + .some X₂ Y₂ h2))
      (alphaDual n (.some 0 0 h1) * alphaDual n (.some X₂ Y₂ h2)) := by
  have hX : (0 : ℚ) ≠ X₂ := hX₂.symm
  have hcurve2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂ := (EnDual_equation_iff n X₂ Y₂).mp h2.1
  have haddX := addX_dual_from_zero hX₂ hcurve2
  have hX3_ne0 : (EnDual n).toAffine.addX 0 X₂ ((EnDual n).toAffine.slope 0 X₂ 0 Y₂) ≠ 0 := by
    rw [haddX]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)) hX₂
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX, alphaDual_some_ne_zero hX3_ne0,
      alphaDual_some_zero, alphaDual_some_ne_zero hX₂, haddX]
  refine ⟨2 * n / X₂, div_ne_zero (mul_ne_zero two_ne_zero hn) hX₂, ?_⟩
  field_simp [hX₂]
  ring

private lemma alphaDual_add_of_X_ne_nonzero {n X₁ Y₁ X₂ Y₂ : ℚ} (hn : n ≠ 0)
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0) (hX : X₁ ≠ X₂)
    (h1 : (EnDual n).toAffine.Nonsingular X₁ Y₁) (h2 : (EnDual n).toAffine.Nonsingular X₂ Y₂) :
    SqEquiv (alphaDual n (.some X₁ Y₁ h1 + .some X₂ Y₂ h2))
      (alphaDual n (.some X₁ Y₁ h1) * alphaDual n (.some X₂ Y₂ h2)) := by
  have hcurve1 : Y₁ ^ 2 = X₁ ^ 3 + 4 * n ^ 2 * X₁ := (EnDual_equation_iff n X₁ Y₁).mp h1.1
  have hcurve2 : Y₂ ^ 2 = X₂ ^ 3 + 4 * n ^ 2 * X₂ := (EnDual_equation_iff n X₂ Y₂).mp h2.1
  have haddX_eq : (EnDual n).toAffine.addX X₁ X₂ ((EnDual n).toAffine.slope X₁ X₂ Y₁ Y₂) =
      ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - X₁ - X₂ := by
    simp [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, hX]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hX,
      alphaDual_some_ne_zero hX₁, alphaDual_some_ne_zero hX₂]
  simp only [alphaDual, haddX_eq]
  set X₃ := ((Y₁ - Y₂) / (X₁ - X₂)) ^ 2 - X₁ - X₂
  by_cases hX₃ : X₃ = 0
  · simp only [hX₃, ↓reduceIte]
    have hprod : X₁ * X₂ = 4 * n ^ 2 :=
      nu_zero_dual_of_addX_zero hX₁ hX₂ hX hcurve1 hcurve2 hX₃
    rw [hprod]
    refine ⟨1 / (2 * n), one_div_ne_zero (mul_ne_zero two_ne_zero hn), ?_⟩
    field_simp [hn]
    norm_num
  · simp only [hX₃, ↓reduceIte]
    have hvieta := vieta_dual_addX_identity hX hcurve1 hcurve2
    dsimp only at hvieta
    change X₁ * X₂ * X₃ = (Y₁ - (Y₁ - Y₂) / (X₁ - X₂) * X₁) ^ 2 at hvieta
    set nu := Y₁ - (Y₁ - Y₂) / (X₁ - X₂) * X₁
    have hnu0 : nu ≠ 0 := by
      intro hnu
      apply mul_ne_zero (mul_ne_zero hX₁ hX₂) hX₃
      rw [hvieta, hnu]
      ring
    have h12 : X₁ * X₂ ≠ 0 := mul_ne_zero hX₁ hX₂
    refine ⟨nu / (X₁ * X₂), div_ne_zero hnu0 h12, ?_⟩
    calc
      X₃ = (X₁ * X₂ * X₃) / (X₁ * X₂) := by field_simp [h12]
      _ = nu ^ 2 / (X₁ * X₂) := by rw [hvieta]
      _ = (X₁ * X₂) * (nu / (X₁ * X₂)) ^ 2 := by field_simp [h12]

/-- Multiplicative square-class property for `α'` on `E'_n(ℚ)`. -/
theorem alphaDual_add_sq_equiv {n : ℚ} (hn : n ≠ 0) (Q₁ Q₂ : (EnDual n).toAffine.Point) :
    SqEquiv (alphaDual n (Q₁ + Q₂)) (alphaDual n Q₁ * alphaDual n Q₂) := by
  rcases Q₁ with _ | ⟨X₁, Y₁, h₁⟩
  · change SqEquiv (alphaDual n (0 + Q₂)) (alphaDual n 0 * alphaDual n Q₂)
    rw [zero_add, alphaDual_zero, one_mul]
  rcases Q₂ with _ | ⟨X₂, Y₂, h₂⟩
  · change SqEquiv (alphaDual n (.some X₁ Y₁ h₁ + 0)) (alphaDual n (.some X₁ Y₁ h₁) * alphaDual n 0)
    rw [add_zero, alphaDual_zero, mul_one]
  by_cases hX : X₁ = X₂
  · subst hX
    by_cases hY : Y₁ = (EnDual n).toAffine.negY X₁ Y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hY, alphaDual_zero]
      have hα : alphaDual n (.some X₁ Y₁ h₁) = alphaDual n (.some X₁ Y₂ h₂) := by simp [alphaDual]
      rw [hα]
      have ha0 : alphaDual n (.some X₁ Y₂ h₂) ≠ 0 := alphaDual_ne_zero n _
      refine ⟨(alphaDual n (.some X₁ Y₂ h₂))⁻¹, inv_ne_zero ha0, ?_⟩
      field_simp [ha0]
    · have hY_eq : Y₁ = Y₂ := by
        have e1 := (EnDual_equation_iff n X₁ Y₁).mp h₁.1
        have e2 := (EnDual_equation_iff n X₁ Y₂).mp h₂.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e1.trans e2.symm) with rfl | hneg
        · rfl
        · exfalso; apply hY
          simpa [EnDual, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hneg
      subst hY_eq
      exact alphaDual_add_self_of_Y_ne hn hY h₁
  · by_cases hX₁ : X₁ = 0
    · subst hX₁
      have hY₁ : Y₁ = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y₁).mp h₁.1)
      subst hY₁
      exact alphaDual_add_from_zero hn (Ne.symm hX) h₁ h₂
    · by_cases hX₂ : X₂ = 0
      · subst hX₂
        have hY₂ : Y₂ = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y₂).mp h₂.1)
        subst hY₂
        rw [add_comm, mul_comm]
        exact alphaDual_add_from_zero hn hX₁ h₂ h₁
      · exact alphaDual_add_of_X_ne_nonzero hn hX₁ hX₂ hX h₁ h₂

/-- Dual 2-descent group homomorphism `α' : E'_n(ℚ) →+ Additive (ℚˣ / (ℚˣ)²)`. -/
noncomputable def alphaDualHom {n : ℚ} (hn : n ≠ 0) :
    (EnDual n).toAffine.Point →+ Additive SqClass where
  toFun Q := Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual n Q) (alphaDual_ne_zero n Q)))
  map_zero' := by
    have hu : Units.mk0 (alphaDual n 0) (alphaDual_ne_zero n 0) = 1 := by ext; simp
    change Additive.ofMul (QuotientGroup.mk _) = 0
    rw [hu, QuotientGroup.mk_one]
    rfl
  map_add' Q₁ Q₂ := by
    rw [← ofMul_mul, ← QuotientGroup.mk_mul]
    congr 1
    rw [quotient_mk_eq_iff_sqEquiv]
    simpa using alphaDual_add_sq_equiv hn Q₁ Q₂

private lemma padicValRat_2n_eq_zero {n : ℤ} {p : ℕ} [Fact p.Prime]
    (hp_ndvd : ¬ (p : ℤ) ∣ 2 * n) : padicValRat p ((2 * n : ℤ) : ℚ) = 0 := by
  rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd hp_ndvd, Nat.cast_zero]

/-- Finite-support valuation theorem on `E'_n`: for `p ∤ 2n`, `padicValRat p X` is even. -/
theorem even_padicValRat_of_dual_curve {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ (p : ℤ) ∣ 2 * n) {X Y : ℚ} (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * (n : ℚ) ^ 2 * X) :
    Even (padicValRat p X) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv2n : padicValRat p (4 * (n : ℚ) ^ 2) = 0 := by
    have h4n : 4 * (n : ℚ) ^ 2 = (((2 * n : ℤ) : ℚ)) ^ 2 := by push_cast; ring
    rw [h4n, padicValRat.pow, padicValRat_2n_eq_zero hp_ndvd, mul_zero]
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h4n0 : 4 * (n : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hnQ)
  have hY : Y ≠ 0 := EnDual_Y_ne_zero hnQ hX hcurve
  rcases lt_trichotomy (padicValRat p X) 0 with hvX_neg | hvX_zero | hvX_pos
  · have hsum_ne : X ^ 3 + 4 * (n : ℚ) ^ 2 * X ≠ 0 := hcurve ▸ pow_ne_zero 2 hY
    have hlt : padicValRat p (X ^ 3) < padicValRat p (4 * (n : ℚ) ^ 2 * X) := by
      rw [padicValRat.mul h4n0 hX, padicValRat.pow, hv2n]
      omega
    have hval := padicValRat.add_eq_of_lt hsum_ne (pow_ne_zero 3 hX) (mul_ne_zero h4n0 hX) hlt
    have hval_y : padicValRat p (Y ^ 2) = 3 * padicValRat p X := by
      rw [hcurve, hval, padicValRat.pow]
      simp
    rw [padicValRat.pow] at hval_y
    exact ⟨padicValRat p Y - padicValRat p X, by omega⟩
  · exact ⟨0, by omega⟩
  · have hsum_ne : 4 * (n : ℚ) ^ 2 + X ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_ne_zero hnQ)) (sq_nonneg X)).ne'
    have hlt : padicValRat p (4 * (n : ℚ) ^ 2) < padicValRat p (X ^ 2) := by
      rw [hv2n, padicValRat.pow]
      omega
    have hval_sum : padicValRat p (X ^ 2 + 4 * (n : ℚ) ^ 2) = 0 := by
      rw [add_comm, padicValRat.add_eq_of_lt hsum_ne h4n0 (pow_ne_zero 2 hX) hlt, hv2n]
    have hsum_ne' : X ^ 2 + 4 * (n : ℚ) ^ 2 ≠ 0 := by rwa [add_comm]
    have hval_y : padicValRat p (Y ^ 2) = padicValRat p X := by
      calc
        padicValRat p (Y ^ 2) = padicValRat p (X * (X ^ 2 + 4 * (n : ℚ) ^ 2)) := by
          rw [hcurve]; ring_nf
        _ = padicValRat p X + padicValRat p (X ^ 2 + 4 * (n : ℚ) ^ 2) :=
          padicValRat.mul hX hsum_ne'
        _ = padicValRat p X := by rw [hval_sum, add_zero]
    rw [padicValRat.pow] at hval_y
    exact ⟨padicValRat p Y, by omega⟩

/-- `im(alphaDualHom)` lands inside `Q_S_2 (supportPrimes n)` and is finite. -/
theorem alphaDualHom_mem_Q_S_2 {n : ℤ} (hn : n ≠ 0) (Q : (EnDual (n : ℚ)).toAffine.Point) :
    (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) Q).toMul ∈ Q_S_2 (supportPrimes n) := by
  intro p hp hpS
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  rcases Q with _ | ⟨X, Y, hns⟩
  · rw [show (Affine.Point.zero : (EnDual (n : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alphaDual_zero]
    simp
  · by_cases hX : X = 0
    · subst hX
      rw [Units.val_mk0, alphaDual_some_zero]
      simp
    · rw [Units.val_mk0, alphaDual_some_ne_zero hX]
      have hp_ndvd : ¬ (p : ℤ) ∣ 2 * n := by
        intro hdvd
        apply hpS
        rw [supportPrimes, Nat.mem_primeFactors]
        refine ⟨hp, ?_, by omega⟩
        rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
        exact hdvd
      exact even_padicValRat_of_dual_curve hn hp hp_ndvd hX
        ((EnDual_equation_iff (n : ℚ) X Y).mp hns.1)

theorem finite_range_alphaDualHom {n : ℤ} (hn : n ≠ 0) :
    Finite (Set.range (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) := by
  have : Finite (Q_S_2 (supportPrimes n)) := finite_Q_S_2 (supportPrimes n)
  let f : Set.range (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0)) →
      Q_S_2 (supportPrimes n) :=
    fun y => ⟨y.1.toMul, by
      obtain ⟨Q, hQ⟩ := y.2
      exact hQ ▸ alphaDualHom_mem_Q_S_2 hn Q⟩
  refine Finite.of_injective f ?_
  intro y₁ y₂ h
  have hval : (f y₁ : SqClass) = (f y₂ : SqClass) := congrArg Subtype.val h
  exact Subtype.ext (Additive.toMul.injective hval)

end DualDescent

section PhiAndExactnessAtEnDual

/-- Point-level 2-isogeny `φ : E_n(ℚ) → E'_n(ℚ)`. -/
def phiPoint {n : ℚ} (hn : n ≠ 0) :
    (En n).toAffine.Point → (EnDual n).toAffine.Point
  | .zero => 0
  | .some x y h =>
      if hx : x = 0 then 0
      else .some (phiX n x y) (phiY n x y)
        (EnDual_nonsingular_of_eq hn (phi_on_dual_curve hx ((En_equation_iff n x y).mp h.1)))

/-- Composition law `φ̂(φ(P)) = P + P` for every rational point `P : E_n(ℚ)`. -/
theorem phiHat_comp_phiPoint {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    phiHatHom hn (phiPoint hn P) = P + P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change phiHatHom hn (phiPoint hn 0) = 0 + 0
    simp [phiPoint]
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using (En_equation_iff n 0 y).mp hns.1)
      subst hy
      have h2T : (.some 0 0 hns + .some 0 0 hns : (En n).toAffine.Point) = 0 := by
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      rw [h2T]
      simp [phiPoint]
    · by_cases hy : y = 0
      · subst hy
        have hphiX0 : phiX n x 0 = 0 := by simp [phiX]
        have h2T : (.some x 0 hns + .some x 0 hns : (En n).toAffine.Point) = 0 := by
          apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
        rw [h2T]
        change phiHatPoint hn (phiPoint hn (.some x 0 hns)) = 0
        simp [phiPoint, hx, phiHatPoint, hphiX0]
      · have hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x := (En_equation_iff n x y).mp hns.1
        obtain ⟨hphiX0, hcompX, hcompY⟩ := phiHat_comp_phi_eq_double hx hy hcurve
        have hy_neg : y ≠ (En n).toAffine.negY x y := by
          simp only [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
          intro h0; apply hy; linarith
        have haddX : (En n).toAffine.addX x x ((En n).toAffine.slope x x y y) = doubleX n x y := by
          have hy' : y ≠ -y := by intro h0; apply hy; linarith
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope, hy', doubleX, doubleLam]
          field_simp [hy]; ring
        have haddY : (En n).toAffine.addY x x y ((En n).toAffine.slope x x y y) = doubleY n x y := by
          have hy' : y ≠ -y := by intro h0; apply hy; linarith
          simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
                WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
                WeierstrassCurve.Affine.negY, hy', doubleY, doubleX, doubleLam]
          field_simp [hy]; ring
        change phiHatPoint hn (phiPoint hn (.some x y hns)) = .some x y hns + .some x y hns
        simp only [phiPoint, hx, ↓reduceDIte, phiHatPoint, hphiX0]
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
            WeierstrassCurve.Affine.Point.some.injEq, haddX, haddY]
        exact ⟨hcompX, hcompY⟩

/-- **Exactness at `E'_n`**: every element of `ker(alphaDualHom)` lies in `im(phiPoint)`. -/
theorem ker_alphaDualHom_le_range_phiPoint {n : ℚ} (hn : n ≠ 0)
    (Q : (EnDual n).toAffine.Point) (hQ : Q ∈ (alphaDualHom hn).ker) :
    ∃ P : (En n).toAffine.Point, phiPoint hn P = Q := by
  rw [AddMonoidHom.mem_ker] at hQ
  rcases Q with _ | ⟨X, Y, hns⟩
  · exact ⟨0, rfl⟩
  · by_cases hX : X = 0
    · subst hX
      have hY : Y = 0 := sq_eq_zero_iff.mp (by simpa using (EnDual_equation_iff n 0 Y).mp hns.1)
      subst hY
      have hn_ns : (En n).toAffine.Nonsingular n 0 := En_nonsingular_of_eq hn (by ring)
      refine ⟨.some n 0 hn_ns, ?_⟩
      simp only [phiPoint, hn, ↓reduceDIte, WeierstrassCurve.Affine.Point.some.injEq]
      simp [phiX, phiY]
    · have hmk : QuotientGroup.mk (Units.mk0 (alphaDual n (.some X Y hns))
          (alphaDual_ne_zero n _)) = (1 : SqClass) := Additive.ofMul.injective hQ
      rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff, Units.val_mk0,
          alphaDual_some_ne_zero hX] at hmk
      obtain ⟨u, hu0, hXu⟩ := hmk
      have hXu' : X = u ^ 2 := by linarith
      have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp hns.1
      obtain ⟨t, ht⟩ : ∃ t : ℚ, t = Y / u := ⟨Y / u, rfl⟩
      have hYt : Y = u * t := by rw [ht]; field_simp [hu0]
      have ht_sq : t ^ 2 = u ^ 4 + 4 * n ^ 2 := by
        rw [ht]
        field_simp [hu0]
        rw [hcurve, hXu']
        ring
      set x : ℚ := (u ^ 2 + t) / 2
      set y : ℚ := u * x
      have hx_ne0 : x ≠ 0 := by
        intro hx0
        have hprod : ((u ^ 2 + t) / 2) * ((u ^ 2 - t) / 2) = -n ^ 2 := by
          linear_combination -(1 / 4 : ℚ) * ht_sq
        rw [show (u ^ 2 + t) / 2 = x from rfl, hx0] at hprod
        simp at hprod
        exact hn hprod
      have hEn : y ^ 2 = x ^ 3 - n ^ 2 * x := by
        dsimp only [y, x]
        have ht3 : t ^ 3 = t * (u ^ 4 + 4 * n ^ 2) := by
          rw [show t ^ 3 = t * t ^ 2 by ring, ht_sq]
        ring_nf
        rw [ht3, ht_sq]
        ring
      have hP : (En n).toAffine.Nonsingular x y := En_nonsingular_of_eq hn hEn
      refine ⟨.some x y hP, ?_⟩
      simp only [phiPoint, hx_ne0, ↓reduceDIte, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩
      · simp only [phiX, y]
        field_simp [hx_ne0]
        linarith [hXu']
      · simp only [phiY, y]
        have hsum : x ^ 2 + n ^ 2 = x * t := by
          dsimp only [x]
          ring_nf
          rw [ht_sq]
          ring
        rw [hsum]
        field_simp [hx_ne0]
        linarith [hYt]

end PhiAndExactnessAtEnDual

section WeakMordellWeilTheorem

private lemma finite_of_finite_subgroup_and_quotient {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (hH : Finite H) (hQ : Finite (G ⧸ H)) : Finite G := by
  let f : G → H × (G ⧸ H) := fun g =>
    (⟨g - Quotient.out (QuotientAddGroup.mk g), by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (Quotient.out_eq (QuotientAddGroup.mk g)).symm⟩,
     QuotientAddGroup.mk g)
  refine Finite.of_injective f ?_
  intro g₁ g₂ h
  obtain ⟨hsub, hq⟩ := Prod.ext_iff.mp h
  have hval : g₁ - Quotient.out (QuotientAddGroup.mk g₁) =
      g₂ - Quotient.out (QuotientAddGroup.mk g₂) := congrArg Subtype.val hsub
  have hq' : QuotientAddGroup.mk (s := H) g₁ = QuotientAddGroup.mk g₂ := hq
  rw [hq'] at hval
  exact sub_left_inj.mp hval

/-- **Weak Mordell–Weil Theorem for congruent-number curves `E_n`**:
for every nonzero integer `n`, the quotient `E_n(ℚ) / 2 E_n(ℚ)` is finite. -/
theorem weak_mordell_weil (n : ℤ) (hn : n ≠ 0) :
    Finite ((En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ)) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let E := (En (n : ℚ)).toAffine.Point
  let D : AddSubgroup E := doubleSubgroup (n : ℚ)
  let K : AddSubgroup E := (alphaHom hnQ).ker
  have hDK : D ≤ K := doubleSubgroup_le_ker_alphaHom hnQ
  -- 1. E / K is finite via alphaHom : E →+ Additive SqClass
  have hEK_fin : Finite (E ⧸ K) := by
    have hrange : Finite (alphaHom hnQ).range := finite_range_alphaHom hn
    exact Finite.of_equiv (alphaHom hnQ).range
      (QuotientAddGroup.quotientKerEquivRange (alphaHom hnQ)).symm.toEquiv
  -- 2. K / D (= K.map mk' D) is finite via surjection from range(alphaDualHom)
  let K' : AddSubgroup (E ⧸ D) := K.map (QuotientAddGroup.mk' D)
  have hKD_fin : Finite K' := by
    have hdual_fin : Finite (alphaDualHom hnQ).range := finite_range_alphaDualHom hn
    let eDual := QuotientAddGroup.quotientKerEquivRange (alphaDualHom hnQ)
    let g : (alphaDualHom hnQ).range → K' := fun y =>
      let Q := Quotient.out (eDual.symm y)
      ⟨QuotientAddGroup.mk' D (phiHatHom hnQ Q),
        ⟨phiHatHom hnQ Q, phiHatPoint_mem_ker_alphaHom hnQ Q, rfl⟩⟩
    refine Finite.of_surjective g ?_
    rintro ⟨k', P, hPK, rfl⟩
    obtain ⟨Q, rfl⟩ := ker_alphaHom_le_range_phiHatHom hnQ P hPK
    let y : (alphaDualHom hnQ).range := ⟨alphaDualHom hnQ Q, Q, rfl⟩
    refine ⟨y, ?_⟩
    ext1
    change QuotientAddGroup.mk' D (phiHatHom hnQ (Quotient.out (eDual.symm y))) =
      QuotientAddGroup.mk' D (phiHatHom hnQ Q)
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    have hmkQ : QuotientAddGroup.mk (s := (alphaDualHom hnQ).ker)
        (Quotient.out (eDual.symm y)) = QuotientAddGroup.mk Q := by
      have hy_eq : eDual (QuotientAddGroup.mk Q) = y := rfl
      rw [← hy_eq, AddEquiv.symm_apply_apply]
      exact Quotient.out_eq _
    rw [QuotientAddGroup.eq] at hmkQ
    obtain ⟨P0, hP0⟩ := ker_alphaDualHom_le_range_phiPoint hnQ _ hmkQ
    have hdiff : -(phiHatHom hnQ (Quotient.out (eDual.symm y))) + phiHatHom hnQ Q = P0 + P0 := by
      calc
        -(phiHatHom hnQ (Quotient.out (eDual.symm y))) + phiHatHom hnQ Q
            = phiHatHom hnQ (-Quotient.out (eDual.symm y) + Q) := by simp [map_add, map_neg]
        _ = phiHatHom hnQ (phiPoint hnQ P0) := by rw [hP0]
        _ = P0 + P0 := phiHat_comp_phiPoint hnQ P0
    rw [hdiff]
    exact ⟨P0, rfl⟩
  -- 3. (E / D) / K' ≃+ (E / K) is finite by the third isomorphism theorem
  have hQuot_fin : Finite ((E ⧸ D) ⧸ K') := by
    let e3 := QuotientAddGroup.quotientQuotientEquivQuotient D K hDK
    exact Finite.of_equiv (E ⧸ K) e3.symm.toEquiv
  exact finite_of_finite_subgroup_and_quotient K' hKD_fin hQuot_fin

end WeakMordellWeilTheorem

end Bsd389a1
