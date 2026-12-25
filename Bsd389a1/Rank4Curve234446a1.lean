import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cremona 234446a1: Smallest-Conductor Rank-4 Elliptic Curve over `ℚ`

Formalization of Cremona `234446a1` (`N = 234446`, rank `r = 4`, trivial torsion):
`E234446a1 : y^2 + x * y = x^3 - x^2 - 79 * x + 289` (`[1, -1, 0, -79, 289]`).
- Minimal discriminant `Δ = 468892`
- Four independent rational generators `P1 = (6, -1)`, `P2 = (4, 3)`, `P3 = (5, -2)`, `P4 = (8, 7)`
- Exact chord-and-tangent arithmetic (`2*P1`, `2*P2`, `2*P3`, `2*P4`, and all 6 pairwise sums `Pi + Pj`)
- Finite-field point counts at good primes `p = 3, 5, 7` (`7, 10, 13`)
-/

namespace Bsd389a1.Curve234446a1

open WeierstrassCurve

/-- Minimal Weierstrass model of Cremona `234446a1` over `ℚ`:
`y² + x*y = x³ - x² - 79*x + 289`. -/
def E234446a1 : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 0
  a₄ := -79
  a₆ := 289

/-- The minimal discriminant of Cremona `234446a1` is `Δ = 468892 = 2 * 234446`. -/
theorem E234446a1_discriminant : E234446a1.Δ = 468892 := by
  simp [E234446a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

/-- Since `Δ = 468892 ≠ 0` in `ℚ`, `E234446a1` is nonsingular (smooth) over `ℚ`. -/
theorem E234446a1_disc_ne_zero : E234446a1.Δ ≠ 0 := by
  rw [E234446a1_discriminant]
  norm_num

section RationalPoints

private lemma nonsingular_of_eq {x y : ℚ}
    (heq : y ^ 2 + x * y - (x ^ 3 - x ^ 2 - 79 * x + 289) = 0)
    (hns : y - (3 * x ^ 2 - 2 * x - 79) ≠ 0 ∨ 2 * y + x ≠ 0) :
    E234446a1.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E234446a1, WeierstrassCurve.toAffine]
  have h1 : y ^ 2 + 1 * x * y + 0 * y - (x ^ 3 + (-1) * x ^ 2 + (-79) * x + 289) = 0 := by
    linear_combination heq
  refine ⟨h1, ?_⟩
  rcases hns with hx | hy
  · left
    rwa [show (1 : ℚ) * y - (3 * x ^ 2 + 2 * (-1) * x + (-79)) = y - (3 * x ^ 2 - 2 * x - 79) by
      ring]
  · right
    rwa [show (2 : ℚ) * y + 1 * x + 0 = 2 * y + x by ring]

lemma P1_nonsingular : E234446a1.toAffine.Nonsingular 6 (-1) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_nonsingular : E234446a1.toAffine.Nonsingular 4 3 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P3_nonsingular : E234446a1.toAffine.Nonsingular 5 (-2) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P4_nonsingular : E234446a1.toAffine.Nonsingular 8 7 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P1_nonsingular : E234446a1.toAffine.Nonsingular (55 / 4) (-381 / 8) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P2_nonsingular : E234446a1.toAffine.Nonsingular (161 / 25) (101 / 125) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P3_nonsingular : E234446a1.toAffine.Nonsingular 123 1295 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma two_P4_nonsingular : E234446a1.toAffine.Nonsingular (705 / 121) (-5237 / 1331) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P2_nonsingular : E234446a1.toAffine.Nonsingular (-7) (-18) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P3_nonsingular : E234446a1.toAffine.Nonsingular (-8) 23 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P1_add_P4_nonsingular : E234446a1.toAffine.Nonsingular 7 (-10) :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_add_P3_nonsingular : E234446a1.toAffine.Nonsingular 12 25 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P2_add_P4_nonsingular : E234446a1.toAffine.Nonsingular (-9) 19 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

lemma P3_add_P4_nonsingular : E234446a1.toAffine.Nonsingular 0 17 :=
  nonsingular_of_eq (by norm_num) (Or.inr (by norm_num))

/-- Generator `P1 = (6, -1)` on `E234446a1(ℚ)`. -/
def P1 : E234446a1.toAffine.Point := .some 6 (-1) P1_nonsingular

/-- Generator `P2 = (4, 3)` on `E234446a1(ℚ)`. -/
def P2 : E234446a1.toAffine.Point := .some 4 3 P2_nonsingular

/-- Generator `P3 = (5, -2)` on `E234446a1(ℚ)`. -/
def P3 : E234446a1.toAffine.Point := .some 5 (-2) P3_nonsingular

/-- Generator `P4 = (8, 7)` on `E234446a1(ℚ)`. -/
def P4 : E234446a1.toAffine.Point := .some 8 7 P4_nonsingular

/-- Exact doubling: `P1 + P1 = (55 / 4, -381 / 8)`. -/
theorem two_P1_eq :
    P1 + P1 = .some (55 / 4) (-381 / 8) two_P1_nonsingular := by
  have hy : (-1 : ℚ) ≠ E234446a1.toAffine.negY 6 (-1) := by
    simp [E234446a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P1, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P2 + P2 = (161 / 25, 101 / 125)`. -/
theorem two_P2_eq :
    P2 + P2 = .some (161 / 25) (101 / 125) two_P2_nonsingular := by
  have hy : (3 : ℚ) ≠ E234446a1.toAffine.negY 4 3 := by
    simp [E234446a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P2, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P3 + P3 = (123, 1295)`. -/
theorem two_P3_eq :
    P3 + P3 = .some 123 1295 two_P3_nonsingular := by
  have hy : (-2 : ℚ) ≠ E234446a1.toAffine.negY 5 (-2) := by
    simp [E234446a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P3, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact doubling: `P4 + P4 = (705 / 121, -5237 / 1331)`. -/
theorem two_P4_eq :
    P4 + P4 = .some (705 / 121) (-5237 / 1331) two_P4_nonsingular := by
  have hy : (7 : ℚ) ≠ E234446a1.toAffine.negY 8 7 := by
    simp [E234446a1, WeierstrassCurve.Affine.negY]
    norm_num
  rw [P4, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P2 = (-7, -18)`. -/
theorem P1_add_P2_eq :
    P1 + P2 = .some (-7) (-18) P1_add_P2_nonsingular := by
  have hx : (6 : ℚ) ≠ 4 := by norm_num
  rw [P1, P2, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P3 = (-8, 23)`. -/
theorem P1_add_P3_eq :
    P1 + P3 = .some (-8) 23 P1_add_P3_nonsingular := by
  have hx : (6 : ℚ) ≠ 5 := by norm_num
  rw [P1, P3, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P1 + P4 = (7, -10)`. -/
theorem P1_add_P4_eq :
    P1 + P4 = .some 7 (-10) P1_add_P4_nonsingular := by
  have hx : (6 : ℚ) ≠ 8 := by norm_num
  rw [P1, P4, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P2 + P3 = (12, 25)`. -/
theorem P2_add_P3_eq :
    P2 + P3 = .some 12 25 P2_add_P3_nonsingular := by
  have hx : (4 : ℚ) ≠ 5 := by norm_num
  rw [P2, P3, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P2 + P4 = (-9, 19)`. -/
theorem P2_add_P4_eq :
    P2 + P4 = .some (-9) 19 P2_add_P4_nonsingular := by
  have hx : (4 : ℚ) ≠ 8 := by norm_num
  rw [P2, P4, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

/-- Exact addition: `P3 + P4 = (0, 17)`. -/
theorem P3_add_P4_eq :
    P3 + P4 = .some 0 17 P3_add_P4_nonsingular := by
  have hx : (5 : ℚ) ≠ 8 := by norm_num
  rw [P3, P4, WeierstrassCurve.Affine.Point.add_of_X_ne hx,
      WeierstrassCurve.Affine.Point.some.injEq]
  constructor <;>
    simp [E234446a1, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY] <;>
    norm_num

end RationalPoints

section FiniteFieldCounts

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Reduction of `E234446a1` modulo a prime `p` (smooth for odd good primes `p ≠ 117223`). -/
def E234446a1_mod (p : ℕ) [Fact p.Prime] : WeierstrassCurve (ZMod p) where
  a₁ := 1
  a₂ := -1
  a₃ := 0
  a₄ := -79
  a₆ := 289

/-- Decidable characterization of nonsingular affine points on `E234446a1_mod p`. -/
lemma nonsingular_mod_iff (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    (E234446a1_mod p).toAffine.Nonsingular x y ↔
      y ^ 2 + x * y - (x ^ 3 - x ^ 2 - 79 * x + 289) = 0 ∧
        (y - (3 * x ^ 2 - 2 * x - 79) ≠ 0 ∨ 2 * y + x ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  dsimp [E234446a1_mod, WeierstrassCurve.toAffine]
  have h_eq : y ^ 2 + 1 * x * y + 0 * y - (x ^ 3 + (-1) * x ^ 2 + (-79) * x + 289) =
      y ^ 2 + x * y - (x ^ 3 - x ^ 2 - 79 * x + 289) := by ring
  have h_dx : 1 * y - (3 * x ^ 2 + 2 * (-1) * x + (-79)) =
      y - (3 * x ^ 2 - 2 * x - 79) := by ring
  have h_dy : 2 * y + 1 * x + 0 = 2 * y + x := by ring
  rw [h_eq, h_dx, h_dy]

/-- Equivalence between `E234446a1_mod p` affine points (plus infinity) and a decidable subtype. -/
def pointEquiv (p : ℕ) [Fact p.Prime] :
    (E234446a1_mod p).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p //
        xy.2 ^ 2 + xy.1 * xy.2 - (xy.1 ^ 3 - xy.1 ^ 2 - 79 * xy.1 + 289) = 0 ∧
          (xy.2 - (3 * xy.1 ^ 2 - 2 * xy.1 - 79) ≠ 0 ∨ 2 * xy.2 + xy.1 ≠ 0) } where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (nonsingular_mod_iff p x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ => .some x y ((nonsingular_mod_iff p x y).mpr h)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

/-- `#E234446a1(𝔽_3) = 7`. -/
theorem count_mod_3 : Nat.card (E234446a1_mod 3).toAffine.Point = 7 := by
  rw [Nat.card_congr (pointEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- `#E234446a1(𝔽_5) = 10`. -/
theorem count_mod_5 : Nat.card (E234446a1_mod 5).toAffine.Point = 10 := by
  rw [Nat.card_congr (pointEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- `#E234446a1(𝔽_7) = 13`. -/
theorem count_mod_7 : Nat.card (E234446a1_mod 7).toAffine.Point = 13 := by
  rw [Nat.card_congr (pointEquiv 7), Nat.card_eq_fintype_card]
  decide

/-- Coprimality of `#E234446a1(𝔽_3) = 7` and `#E234446a1(𝔽_5) = 10`. -/
theorem gcd_7_10 : Nat.gcd 7 10 = 1 := by decide

end FiniteFieldCounts

end Bsd389a1.Curve234446a1
