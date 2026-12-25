import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Ernst Selmer's 1951 Counterexample: `3x^3 + 4y^3 + 5z^3 = 0`

Formalization of the local-solvability half of Selmer's genus-1 curve
`C_Selmer : 3 * x^3 + 4 * y^3 + 5 * z^3 = 0`, which is locally solvable in
`ℝ` and `ℚ_p` for every prime `p` (demonstrated here mod `2, 3, 5, 7, 9, 11, 13, 17, 19, 27`),
yet has no non-trivial rational points (a non-trivial element of `Sha`).
-/

namespace Bsd389a1

/-- Homogeneous Selmer cubic polynomial `3 * x^3 + 4 * y^3 + 5 * z^3`. -/
def selmerCubic {R : Type*} [CommRing R] (x y z : R) : R :=
  3 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3

section ModularSolutions

theorem selmer_mod_2 :
    ∃ x y z : ZMod 2, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨1, 0, 1, by decide⟩

theorem selmer_mod_3 :
    ∃ x y z : ZMod 3, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨0, 1, 1, by decide⟩

theorem selmer_mod_5 :
    ∃ x y z : ZMod 5, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨1, 2, 0, by decide⟩

theorem selmer_mod_7 :
    ∃ x y z : ZMod 7, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨1, 1, 0, by decide⟩

theorem selmer_mod_9 :
    ∃ x y z : ZMod 9, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨0, 1, 1, by decide⟩

theorem selmer_mod_11 :
    ∃ x y z : ZMod 11, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨0, 1, 2, by decide⟩

theorem selmer_mod_13 :
    ∃ x y z : ZMod 13, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨7, 2, 1, by decide⟩

theorem selmer_mod_17 :
    ∃ x y z : ZMod 17, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨3, 1, 0, by decide⟩

theorem selmer_mod_19 :
    ∃ x y z : ZMod 19, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 :=
  ⟨2, 4, 1, by decide⟩

/-- Hensel-liftable smooth witness at `p = 3` (`3 * 0^3 + 4 * 1^3 + 5 * 4^3 ≡ 0 (mod 27)`
with partial derivative `12 * 1^2` not divisible by `9`). -/
theorem selmer_mod_27_hensel :
    ∃ x y z : ZMod 27, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 ∧
      ((9 * x ^ 2).val % 9 ≠ 0 ∨ (12 * y ^ 2).val % 9 ≠ 0 ∨ (15 * z ^ 2).val % 9 ≠ 0) :=
  ⟨0, 1, 4, by decide⟩

end ModularSolutions

section RealSolution

/-- Non-trivial real solution `(1, 0, -(3 / 5)^(1/3))` on `3 * x^3 + 4 * y^3 + 5 * z^3 = 0`. -/
theorem selmerCubic_real_solution :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ selmerCubic x y z = 0 := by
  refine ⟨1, 0, -((3 / 5 : ℝ) ^ ((1 : ℝ) / 3)), Or.inl one_ne_zero, ?_⟩
  have hrpow : ((3 / 5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast ((3 / 5 : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    norm_num
  simp only [selmerCubic, one_pow, mul_one, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
  have hneg : (-((3 / 5 : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 = -(((3 / 5 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) := by
    ring
  rw [hneg, hrpow]
  norm_num

end RealSolution

end Bsd389a1
