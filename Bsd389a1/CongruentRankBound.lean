import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic
import Bsd389a1.WeakMordellWeil
import Bsd389a1.FermatRightTriangle

/-!
# Exact 2-Descent Rank & Quotient Cardinality Bounds on `E_n`

Building directly on `Bsd389a1.WeakMordellWeil`, `Bsd389a1.TwoDescentImage`, and
`Bsd389a1.FermatRightTriangle`, we establish:

1. `card_quot_doubleSubgroup_le`:
   `|E_n(ℚ) / 2 E_n(ℚ)| ≤ |range(α_n)| * |range(α'_n)|`.
2. `En_two_torsion_card`:
   the `2`-torsion subgroup `{ P : E_n(ℚ) // P + P = 0 }` has exact cardinality `4`
   for every `n ≠ 0` (explicitly `{0, (0, 0), (n, 0), (-n, 0)}`).
3. `En1_card_eq_four`:
   for `E_1 : y^2 = x^3 - x`, `|E_1(ℚ)| = 4` (every rational point is `2`-torsion, so `rank(E_1) = 0`).
-/

namespace Bsd389a1

open WeierstrassCurve

section QuotientCardinalityBound

/-- **Exact 2-descent quotient cardinality bound**:
`|E_n(ℚ) / 2 E_n(ℚ)| ≤ |range(α_n)| * |range(α'_n)|` for every `n : ℤ` (`n ≠ 0`). -/
theorem card_quot_doubleSubgroup_le (n : ℤ) (hn : n ≠ 0) :
    Nat.card ((En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ)) ≤
      Nat.card (Set.range (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) *
        Nat.card (Set.range (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) := by
  classical
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let E := (En (n : ℚ)).toAffine.Point
  let D : AddSubgroup E := doubleSubgroup (n : ℚ)
  let K : AddSubgroup E := (alphaHom hnQ).ker
  have hDK : D ≤ K := doubleSubgroup_le_ker_alphaHom hnQ
  let K' : AddSubgroup (E ⧸ D) := K.map (QuotientAddGroup.mk' D)
  have hlag : Nat.card (E ⧸ D) = Nat.card ((E ⧸ D) ⧸ K') * Nat.card K' :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K'
  have hquot_eq : Nat.card ((E ⧸ D) ⧸ K') = Nat.card (Set.range (alphaHom hnQ)) := by
    let e1 : ((E ⧸ D) ⧸ K') ≃+ (E ⧸ K) :=
      QuotientAddGroup.quotientQuotientEquivQuotient D K hDK
    let e2 : (E ⧸ K) ≃+ (alphaHom hnQ).range :=
      QuotientAddGroup.quotientKerEquivRange (alphaHom hnQ)
    have h1 : Nat.card ((E ⧸ D) ⧸ K') = Nat.card (alphaHom hnQ).range :=
      Nat.card_congr (e1.trans e2).toEquiv
    have h2 : (alphaHom hnQ).range ≃ Set.range (alphaHom hnQ) := Equiv.refl _
    exact h1.trans (Nat.card_congr h2)
  have hsub_le : Nat.card K' ≤ Nat.card (Set.range (alphaDualHom hnQ)) := by
    have hdual_fin : Finite (alphaDualHom hnQ).range := finite_range_alphaDualHom hn
    have hK'_fin : Finite K' := by
      have : Finite (E ⧸ D) := weak_mordell_weil n hn
      exact Subtype.finite
    let _instF1 : Fintype (alphaDualHom hnQ).range := Fintype.ofFinite _
    let _instF2 : Fintype K' := Fintype.ofFinite _
    let eDual := QuotientAddGroup.quotientKerEquivRange (alphaDualHom hnQ)
    let g : (alphaDualHom hnQ).range → K' := fun y =>
      let Q := Quotient.out (eDual.symm y)
      ⟨QuotientAddGroup.mk' D (phiHatHom hnQ Q),
        ⟨phiHatHom hnQ Q, phiHatPoint_mem_ker_alphaHom hnQ Q, rfl⟩⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨k', P, hPK, rfl⟩
      obtain ⟨Q, rfl⟩ := (ker_alphaHom_eq_range_phiHatHom hnQ).le hPK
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
    have hfin_le : Fintype.card K' ≤ Fintype.card (alphaDualHom hnQ).range :=
      Fintype.card_le_of_surjective g hg_surj
    have heq_sub : (alphaDualHom hnQ).range ≃ Set.range (alphaDualHom hnQ) := Equiv.refl _
    calc
      Nat.card K' = Fintype.card K' := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (alphaDualHom hnQ).range := hfin_le
      _ = Nat.card (alphaDualHom hnQ).range := Nat.card_eq_fintype_card.symm
      _ = Nat.card (Set.range (alphaDualHom hnQ)) := Nat.card_congr heq_sub
  rw [hlag, hquot_eq]
  exact Nat.mul_le_mul_left _ hsub_le

end QuotientCardinalityBound

section TwoTorsionAndRankZeroE1

/-- Characterization of `2`-torsion points on `E_n(ℚ)` (`n ≠ 0`). -/
theorem En_two_torsion_iff {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    P + P = 0 ↔
      P = 0 ∨
      P = .some 0 0 (En_nonsingular_of_eq hn (by ring)) ∨
      P = .some n 0 (En_nonsingular_of_eq hn (by ring)) ∨
      P = .some (-n) 0 (En_nonsingular_of_eq hn (by ring)) := by
  constructor
  · intro h2P
    rcases P with _ | ⟨x, y, hP⟩
    · left; rfl
    · right
      have hy0 : y = 0 := by
        by_contra hy_ne0
        have hy_neg : y ≠ (En n).toAffine.negY x y := by
          intro h_eq
          apply hy_ne0
          have : y = -y := by
            simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using h_eq
          linarith
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg] at h2P
        cases h2P
      subst hy0
      have hcurve : (0 : ℚ) ^ 2 = x ^ 3 - n ^ 2 * x := (En_equation_iff n x 0).mp hP.1
      have hfac : x * (x - n) * (x + n) = 0 := by linear_combination -hcurve
      rcases mul_eq_zero.mp hfac with hxn | hxp
      · rcases mul_eq_zero.mp hxn with rfl | hxm
        · left; rfl
        · right; left
          have hx : x = n := sub_eq_zero.mp hxm
          subst hx; rfl
      · right; right
        have hx : x = -n := eq_neg_of_add_eq_zero_left hxp
        subst hx; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · have hy : (0 : ℚ) = (En n).toAffine.negY 0 0 := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
    · have hy : (0 : ℚ) = (En n).toAffine.negY n 0 := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
    · have hy : (0 : ℚ) = (En n).toAffine.negY (-n) 0 := by
        simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
      exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy

/-- **Explicit 2-torsion cardinality on `E_n(ℚ)`**:
for any `n ≠ 0`, `E_n(ℚ)[2]` has exact cardinality `4`. -/
theorem En_two_torsion_card {n : ℚ} (hn : n ≠ 0) :
    Nat.card { P : (En n).toAffine.Point // P + P = 0 } = 4 := by
  let P0 : { P : (En n).toAffine.Point // P + P = 0 } := ⟨0, by simp⟩
  let T0 : { P : (En n).toAffine.Point // P + P = 0 } :=
    ⟨.some 0 0 (En_nonsingular_of_eq hn (by ring)),
      (En_two_torsion_iff hn _).mpr (Or.inr (Or.inl rfl))⟩
  let Tp : { P : (En n).toAffine.Point // P + P = 0 } :=
    ⟨.some n 0 (En_nonsingular_of_eq hn (by ring)),
      (En_two_torsion_iff hn _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let Tm : { P : (En n).toAffine.Point // P + P = 0 } :=
    ⟨.some (-n) 0 (En_nonsingular_of_eq hn (by ring)),
      (En_two_torsion_iff hn _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let f : Fin 4 → { P : (En n).toAffine.Point // P + P = 0 } := ![P0, T0, Tp, Tm]
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [f, P0, T0, Tp, Tm] at hval ⊢
      all_goals
        try exact absurd hval hn
        try exact absurd hval.symm hn
      · apply hn; linarith
      · apply hn; linarith
    · rintro ⟨P, hP⟩
      rcases (En_two_torsion_iff hn P).mp hP with h | h | h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact ⟨2, Subtype.ext h.symm⟩
      · exact ⟨3, Subtype.ext h.symm⟩
  calc
    Nat.card { P : (En n).toAffine.Point // P + P = 0 }
        = Nat.card (Fin 4) := (Nat.card_congr (Equiv.ofBijective f hbij)).symm
    _ = 4 := Nat.card_fin 4

/-- Every rational point on `E_1 : y^2 = x^3 - x` is `2`-torsion. -/
theorem En1_two_torsion_all (P : (En (1 : ℚ)).toAffine.Point) : P + P = 0 := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact zero_add 0
  · have hy0 : y = 0 := by
      by_contra hy_ne
      have hcurve : y ^ 2 = x ^ 3 - x := by
        simpa using (En_equation_iff (1 : ℚ) x y).mp hP.1
      exact curve_n1_no_nonzero_rat_point ⟨x, y, hy_ne, hcurve⟩
    have hy : y = (En (1 : ℚ)).toAffine.negY x y := by
      simp [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, hy0]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy

/-- **Complete Mordell–Weil group of `E_1`**:
`E_1(ℚ)` has exact cardinality `4` (rank `0`, torsion `ℤ/2ℤ × ℤ/2ℤ`). -/
theorem En1_card_eq_four : Nat.card ((En (1 : ℚ)).toAffine.Point) = 4 := by
  let e : (En (1 : ℚ)).toAffine.Point ≃ { P : (En (1 : ℚ)).toAffine.Point // P + P = 0 } :=
    { toFun := fun P => ⟨P, En1_two_torsion_all P⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e]
  exact En_two_torsion_card (by norm_num : (1 : ℚ) ≠ 0)

end TwoTorsionAndRankZeroE1

end Bsd389a1
