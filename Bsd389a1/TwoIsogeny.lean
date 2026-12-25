import Mathlib.Tactic

/-!
# Explicit 2-Isogeny on Congruent-Number Elliptic Curves

We formalize the explicit 2-isogeny `φ : E_n → E'_n` and its dual `φ̂ : E'_n → E_n` between
- `E_n  : y^2 = x^3 - n^2 * x`
- `E'_n : Y^2 = X^3 + 4 * n^2 * X`
over `ℚ`, proving curve well-definedness, the square-class property `phiX = (y / x)^2`,
the composition law `φ̂ ∘ φ = [2]`, and concrete evaluations at `P1 = (-25, 300)` on `E_65`.
-/

namespace Bsd389a1

section Maps

/-- X-coordinate of the 2-isogeny `φ : E_n → E'_n`. -/
def phiX (_n x y : ℚ) : ℚ := y ^ 2 / x ^ 2

/-- Y-coordinate of the 2-isogeny `φ : E_n → E'_n`. -/
def phiY (n x y : ℚ) : ℚ := y * (x ^ 2 + n ^ 2) / x ^ 2

/-- X-coordinate of the dual 2-isogeny `φ̂ : E'_n → E_n`. -/
def phiHatX (_n X Y : ℚ) : ℚ := Y ^ 2 / (4 * X ^ 2)

/-- Y-coordinate of the dual 2-isogeny `φ̂ : E'_n → E_n`. -/
def phiHatY (n X Y : ℚ) : ℚ := Y * (X ^ 2 - 4 * n ^ 2) / (8 * X ^ 2)

/-- Tangent slope for doubling `[2](x, y)` on `E_n : y^2 = x^3 - n^2 * x`. -/
def doubleLam (n x y : ℚ) : ℚ := (3 * x ^ 2 - n ^ 2) / (2 * y)

/-- X-coordinate of `[2](x, y)` on `E_n`. -/
def doubleX (n x y : ℚ) : ℚ := (doubleLam n x y) ^ 2 - 2 * x

/-- Y-coordinate of `[2](x, y)` on `E_n`. -/
def doubleY (n x y : ℚ) : ℚ := (doubleLam n x y) * (x - doubleX n x y) - y

end Maps

section CurveWellDefinedness

/-- Every nonzero point `(x, y)` on `E_n` maps under `φ` to a point on `E'_n : Y^2 = X^3 + 4*n^2*X`. -/
theorem phi_on_dual_curve {n x y : ℚ} (hx : x ≠ 0) (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    (phiY n x y) ^ 2 = (phiX n x y) ^ 3 + 4 * n ^ 2 * (phiX n x y) := by
  simp only [phiX, phiY]
  field_simp [hx]
  have hy4 : y ^ 4 = (x ^ 3 - n ^ 2 * x) ^ 2 := by rw [← hcurve]; ring
  rw [hy4]
  ring

/-- Every nonzero point `(X, Y)` on `E'_n` maps under `φ̂` to a point on `E_n : y^2 = x^3 - n^2*x`. -/
theorem phiHat_on_curve {n X Y : ℚ} (hX : X ≠ 0) (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    (phiHatY n X Y) ^ 2 = (phiHatX n X Y) ^ 3 - n ^ 2 * (phiHatX n X Y) := by
  simp only [phiHatX, phiHatY]
  field_simp [hX]
  have hY4 : Y ^ 4 = (X ^ 3 + 4 * n ^ 2 * X) ^ 2 := by rw [← hcurve]; ring
  rw [hY4]
  ring

/-- Key 2-descent square-class property: `phiX n x y = (y / x) ^ 2`. -/
theorem phiX_is_square (n x y : ℚ) : phiX n x y = (y / x) ^ 2 := by
  simp only [phiX, div_pow]

end CurveWellDefinedness

section CompositionLaw

private lemma phiX_ne_zero {n x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    phiX n x y ≠ 0 := by
  simp only [phiX]
  exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)

private lemma phiHatX_comp_phi_eq {n x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    phiHatX n (phiX n x y) (phiY n x y) = doubleX n x y := by
  have hphiX : phiX n x y ≠ 0 := phiX_ne_zero hx hy
  simp only [phiHatX, phiX, phiY, doubleX, doubleLam]
  field_simp [hx, hy, hphiX]
  rw [hcurve]
  ring

private lemma phiHatY_comp_phi_eq {n x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    phiHatY n (phiX n x y) (phiY n x y) = doubleY n x y := by
  have hphiX : phiX n x y ≠ 0 := phiX_ne_zero hx hy
  simp only [phiHatY, phiX, phiY, doubleY, doubleX, doubleLam]
  field_simp [hx, hy, hphiX]
  have hy4 : y ^ 4 = (x ^ 3 - n ^ 2 * x) ^ 2 := by rw [← hcurve]; ring
  rw [hy4, hcurve]
  ring

/-- Composition law `φ̂ ∘ φ = [2]` on `E_n` for any point `(x, y)` with `x ≠ 0` and `y ≠ 0`. -/
theorem phiHat_comp_phi_eq_double {n x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    phiX n x y ≠ 0 ∧
      phiHatX n (phiX n x y) (phiY n x y) = doubleX n x y ∧
      phiHatY n (phiX n x y) (phiY n x y) = doubleY n x y :=
  ⟨phiX_ne_zero hx hy, phiHatX_comp_phi_eq hx hy hcurve, phiHatY_comp_phi_eq hx hy hcurve⟩

end CompositionLaw

section ConcreteE65

/-- Image of `P1 = (-25, 300)` on `E_65` under `φ` is `(144, 2328)` on `E'_65`. -/
theorem phi_E65_P1 : (phiX 65 (-25) 300, phiY 65 (-25) 300) = (144, 2328) := by
  simp only [phiX, phiY]
  norm_num

/-- Doubling `[2]P1` on `E_65` at `P1 = (-25, 300)` gives `(9409 / 144, 93023 / 1728)`. -/
theorem double_E65_P1 :
    (doubleX 65 (-25) 300, doubleY 65 (-25) 300) = (9409 / 144, 93023 / 1728) := by
  simp only [doubleX, doubleY, doubleLam]
  norm_num

end ConcreteE65

end Bsd389a1
