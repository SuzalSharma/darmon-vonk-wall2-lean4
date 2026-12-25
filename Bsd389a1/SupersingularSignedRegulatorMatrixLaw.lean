import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Matrix Determinant Lemma for Kobayashi–Pollack Supersingular Signed $p$-adic Regulators

Formalizes the general $n \times n$ Matrix Determinant Lemma for supersingular signed
$p$-adic height matrices over any commutative ring `R` and finite index type `n`:

  `signedHeightMatrix H lam v := H + lam • Matrix.vecMulVec v v`
  `signedPlusRegulator H v := dotProduct v (H.adjugate.mulVec v)`
  `signedMinusRegulator H := H.det`

Proves:
1. `det_add_vecMulVec`: `(H + Matrix.vecMulVec u v).det = H.det + dotProduct v (H.adjugate.mulVec u)`
2. `signed_regulator_linear_splitting`:
   `(signedHeightMatrix H lam v).det = signedMinusRegulator H + lam * signedPlusRegulator H v`
3. `signed_regulator_scaling`:
   `signedMinusRegulator (p • H0) = p ^ r * signedMinusRegulator H0` and
   `signedPlusRegulator (p • H0) (p • v0) = p ^ (r + 1) * signedPlusRegulator H0 v0`
   (where `r = Fintype.card n`)
4. `signed_regulator_vanishing_criterion`:
   Relates kernel vectors `H.mulVec w = 0` (with `dotProduct v w ≠ 0` or `w ≠ 0`) to
   `signedMinusRegulator H = 0` and `(signedHeightMatrix H lam v).det = lam * signedPlusRegulator H v`
-/

namespace Bsd389a1

section SupersingularSignedRegulatorMatrixLaw

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

def signedHeightMatrix (H : Matrix n n R) (lam : R) (v : n → R) : Matrix n n R :=
  H + lam • Matrix.vecMulVec v v

def signedPlusRegulator (H : Matrix n n R) (v : n → R) : R :=
  dotProduct v (H.adjugate.mulVec v)

def signedMinusRegulator (H : Matrix n n R) : R :=
  H.det

/-! ### 1. General Matrix Determinant Lemma (`det_add_vecMulVec`) -/

private def rowMix (s : Finset n) (H : Matrix n n R) (u v : n → R) : Matrix n n R :=
  fun i j => if i ∈ s then H i j + u i * v j else H i j

private lemma det_updateRow_finset_sum (H : Matrix n n R) (i : n)
    (t : Finset n) (c : n → R) (f : n → n → R) :
    (H.updateRow i (∑ j ∈ t, c j • f j)).det =
      ∑ j ∈ t, c j * (H.updateRow i (f j)).det := by
  induction t using Finset.induction_on with
  | empty =>
    simp [Matrix.det_eq_zero_of_row_eq_zero i]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih,
      Finset.sum_insert ha]

private lemma det_updateRow_eq_adjugate_dot (H : Matrix n n R) (i : n) (v : n → R) :
    (H.updateRow i v).det = ∑ j, v j * H.adjugate j i := by
  have hv : v = ∑ j : n, v j • Pi.single j (1 : R) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_apply]

private lemma det_rowMix_updateRow_eq (s : Finset n) (H : Matrix n n R) (u v : n → R)
    {i : n} (hi : i ∉ s) :
    ((rowMix s H u v).updateRow i v).det = (H.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : rowMix ∅ H u v = H := by ext a b; simp [rowMix]
    rw [h0]
  | @insert k s hk ih =>
    have hki : k ≠ i := fun h => hi (h ▸ Finset.mem_insert_self k s)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have hrow : (rowMix (insert k s) H u v).updateRow i v =
        ((rowMix s H u v).updateRow i v).updateRow k (H k + u k • v) := by
      ext a b
      by_cases hak : a = k
      · subst hak
        simp [rowMix, Matrix.updateRow_apply, hki]
      · by_cases hai : a = i
        · subst hai
          simp [Matrix.updateRow_apply, hak]
        · simp [rowMix, Matrix.updateRow_apply, hak, hai]
    rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hzero : (((rowMix s H u v).updateRow i v).updateRow k v).det = 0 := by
      refine Matrix.det_zero_of_row_eq hki ?_
      ext j
      simp [Matrix.updateRow_apply, hki.symm]
    rw [hzero, mul_zero, add_zero]
    have hsame : ((rowMix s H u v).updateRow i v).updateRow k (H k) =
        (rowMix s H u v).updateRow i v := by
      ext a b
      by_cases hak : a = k
      · subst hak
        simp [rowMix, Matrix.updateRow_apply, hki, hk]
      · simp [Matrix.updateRow_apply, hak]
    rw [hsame, ih his]

private lemma det_rowMix (s : Finset n) (H : Matrix n n R) (u v : n → R) :
    (rowMix s H u v).det = H.det + ∑ i ∈ s, u i * ∑ j, v j * H.adjugate j i := by
  induction s using Finset.induction_on with
  | empty =>
    have hempty : rowMix ∅ H u v = H := by
      ext a b; simp [rowMix]
    rw [hempty, Finset.sum_empty, add_zero]
  | @insert i s hi ih =>
    have hrow : rowMix (insert i s) H u v =
        (rowMix s H u v).updateRow i (H i + u i • v) := by
      ext a b
      by_cases hai : a = i
      · subst hai
        simp [rowMix, Matrix.updateRow_apply]
      · simp [rowMix, Matrix.updateRow_apply, hai]
    have hsame : (rowMix s H u v).updateRow i (H i) = rowMix s H u v := by
      ext a b
      by_cases hai : a = i
      · subst hai
        simp [rowMix, Matrix.updateRow_apply, hi]
      · simp [Matrix.updateRow_apply, hai]
    rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hsame, ih,
      det_rowMix_updateRow_eq s H u v hi, det_updateRow_eq_adjugate_dot,
      Finset.sum_insert hi]
    ring

theorem det_add_vecMulVec (H : Matrix n n R) (u v : n → R) :
    (H + Matrix.vecMulVec u v).det = H.det + dotProduct v (H.adjugate.mulVec u) := by
  have hmix : H + Matrix.vecMulVec u v = rowMix Finset.univ H u v := by
    ext i j
    simp [rowMix, Matrix.vecMulVec]
  rw [hmix, det_rowMix]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-! ### 2. Linear Splitting of the Signed Height Matrix Determinant -/

theorem signed_regulator_linear_splitting (H : Matrix n n R) (lam : R) (v : n → R) :
    (signedHeightMatrix H lam v).det =
      signedMinusRegulator H + lam * signedPlusRegulator H v := by
  unfold signedHeightMatrix signedMinusRegulator signedPlusRegulator
  have hsmul : lam • Matrix.vecMulVec v v = Matrix.vecMulVec (lam • v) v := by
    ext i j
    simp [Matrix.vecMulVec, mul_assoc]
  rw [hsmul, det_add_vecMulVec]
  have hmul : H.adjugate.mulVec (lam • v) = lam • H.adjugate.mulVec v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul]

/-! ### 3. Universal Scaling Laws (`v_p(R_p^-) ≥ r` and `v_p(R_p^+) ≥ r + 1`) -/

theorem signed_regulator_scaling (H0 : Matrix n n R) (v0 : n → R) (p : R)
    {r : ℕ} (hr : Fintype.card n = r) :
    signedMinusRegulator (p • H0) = p ^ r * signedMinusRegulator H0 ∧
    signedPlusRegulator (p • H0) (p • v0) = p ^ (r + 1) * signedPlusRegulator H0 v0 := by
  constructor
  · unfold signedMinusRegulator
    rw [Matrix.det_smul, hr]
  · unfold signedPlusRegulator
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hr
      simp [dotProduct]
    · rw [Matrix.adjugate_smul, hr]
      have hmul : ((p ^ (r - 1) • H0.adjugate).mulVec (p • v0)) =
          (p ^ (r - 1) * p) • (H0.adjugate.mulVec v0) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
      rw [hmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hexp : p * (p ^ (r - 1) * p) = p ^ (r + 1) := by
        have hsub : 1 + (r - 1) + 1 = r + 1 := by omega
        calc p * (p ^ (r - 1) * p) = p ^ 1 * p ^ (r - 1) * p ^ 1 := by ring
          _ = p ^ (1 + (r - 1) + 1) := by rw [← pow_add, ← pow_add]
          _ = p ^ (r + 1) := by rw [hsub]
      calc p * ((p ^ (r - 1) * p) * dotProduct v0 (H0.adjugate.mulVec v0))
          = (p * (p ^ (r - 1) * p)) * dotProduct v0 (H0.adjugate.mulVec v0) := by ring
        _ = p ^ (r + 1) * dotProduct v0 (H0.adjugate.mulVec v0) := by rw [hexp]

/-! ### 4. Vanishing Criterion for Kernel Vectors -/

theorem signed_regulator_vanishing_criterion_commRing (H : Matrix n n R)
    (v w : n → R) (hw : H.mulVec w = 0) :
    signedMinusRegulator H • w = 0 ∧ signedMinusRegulator H * dotProduct v w = 0 := by
  have hadj : signedMinusRegulator H • w = 0 := by
    unfold signedMinusRegulator
    have h1 : (H.adjugate * H).mulVec w = H.adjugate.mulVec (H.mulVec w) :=
      (Matrix.mulVec_mulVec w H.adjugate H).symm
    rw [hw, Matrix.mulVec_zero, Matrix.adjugate_mul] at h1
    have h2 : (H.det • (1 : Matrix n n R)).mulVec w = H.det • w := by
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h2] at h1
    exact h1
  refine ⟨hadj, ?_⟩
  have hdot : dotProduct v (signedMinusRegulator H • w) = 0 := by rw [hadj, dotProduct_zero]
  rw [dotProduct_smul, smul_eq_mul] at hdot
  exact hdot

theorem signed_regulator_vanishing_criterion {D : Type*} [CommRing D] [IsDomain D]
    (H : Matrix n n D) (v w : n → D) (lam : D)
    (hH_sym : H.transpose = H) (hw : H.mulVec w = 0) (hvw : dotProduct v w ≠ 0) :
    signedMinusRegulator H = 0 ∧
    (signedHeightMatrix H lam v).det = lam * signedPlusRegulator H v := by
  have _ := hH_sym
  have hmul : signedMinusRegulator H * dotProduct v w = 0 :=
    (signed_regulator_vanishing_criterion_commRing H v w hw).2
  have hminus : signedMinusRegulator H = 0 := (mul_eq_zero.mp hmul).resolve_right hvw
  refine ⟨hminus, ?_⟩
  rw [signed_regulator_linear_splitting, hminus, zero_add]

end SupersingularSignedRegulatorMatrixLaw

end Bsd389a1
