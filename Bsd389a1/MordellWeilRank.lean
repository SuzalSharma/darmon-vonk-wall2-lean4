import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic
import Bsd389a1.MordellWeil
import Bsd389a1.CongruentRankBound
import Bsd389a1.RankLowerBounds

/-!
# Algebraic Mordell–Weil Rank `mwRank` & 2-Descent Rank Upper Bound

Building on `Bsd389a1.MordellWeil`, `Bsd389a1.CongruentRankBound`, and
`Bsd389a1.RankLowerBounds`, we formalize:

1. `mwRank (n : ℤ) : ℕ := Module.finrank ℤ ((En (n : ℚ)).toAffine.Point)`.
2. General properties (`mwRank_ge_of_linearIndependent`, `mwRank_eq_zero_of_finite`)
   and concrete bounds (`mwRank_1_eq_zero`, `mwRank_5_ge_one`, `mwRank_6_ge_one`, `mwRank_34_ge_two`).
3. **Structure-theorem 2-descent rank bound**:
   - `card_quot_doubleSubgroup_eq`:
     `Nat.card (E_n(ℚ) ⧸ 2 E_n(ℚ)) = 4 * 2 ^ (mwRank n)` for every `n ≠ 0`.
   - `two_pow_mwRank_mul_four_le`:
     `4 * 2 ^ (mwRank n) ≤ Nat.card (Set.range alphaHom) * Nat.card (Set.range alphaDualHom)`.
   - `mwRank_eq_zero_of_card_quot_le_four`:
     if `Nat.card (E_n(ℚ) ⧸ 2 E_n(ℚ)) ≤ 4`, then `mwRank n = 0`.
-/

namespace Bsd389a1

open WeierstrassCurve
open scoped DirectSum

section RankDefinition

/-- Algebraic Mordell–Weil rank of the congruent-number curve `E_n : y^2 = x^3 - n^2 x`. -/
noncomputable def mwRank (n : ℤ) : ℕ :=
  Module.finrank ℤ ((En (n : ℚ)).toAffine.Point)

/-- Any `r` `ℤ`-linearly independent rational points on `E_n(ℚ)` (`n ≠ 0`) give `r ≤ mwRank n`. -/
theorem mwRank_ge_of_linearIndependent {n : ℤ} (hn : n ≠ 0) {r : ℕ}
    (Ps : Fin r → (En (n : ℚ)).toAffine.Point) (h : LinearIndependent ℤ Ps) :
    r ≤ mwRank n := by
  have : Module.Finite ℤ ((En (n : ℚ)).toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr (mordell_weil n hn)
  simpa [mwRank] using h.fintype_card_le_finrank

/-- If `E_n(ℚ)` is finite, then `mwRank n = 0`. -/
theorem mwRank_eq_zero_of_finite {n : ℤ}
    (hfin : Finite ((En (n : ℚ)).toAffine.Point)) : mwRank n = 0 := by
  rw [mwRank, Module.finrank_eq_zero_iff]
  intro P
  have hord : IsOfFinAddOrder P := isOfFinAddOrder_of_finite P
  refine ⟨(addOrderOf P : ℤ), by exact_mod_cast hord.addOrderOf_pos.ne', ?_⟩
  rw [natCast_zsmul]
  exact addOrderOf_nsmul_eq_zero P

/-- `mwRank 1 = 0`, from `En1_card_eq_four`. -/
theorem mwRank_1_eq_zero : mwRank 1 = 0 :=
  mwRank_eq_zero_of_finite (Nat.finite_of_card_ne_zero (by simpa using En1_card_eq_four ▸ by decide))

/-- `1 ≤ mwRank 5`, from `P_5 = (-4, 6)`. -/
theorem mwRank_5_ge_one : 1 ≤ mwRank 5 :=
  mwRank_ge_of_linearIndependent (by norm_num) ![E5_P] E5_linearIndependent

/-- `1 ≤ mwRank 6`, from `P_6 = (-3, 9)`. -/
theorem mwRank_6_ge_one : 1 ≤ mwRank 6 :=
  mwRank_ge_of_linearIndependent (by norm_num) ![E6_P] E6_linearIndependent

/-- `2 ≤ mwRank 34`, from `P_1 = (-16, 120)` and `P_2 = (-2, 48)`. -/
theorem mwRank_34_ge_two : 2 ≤ mwRank 34 :=
  mwRank_ge_of_linearIndependent (by norm_num) ![E34_P1, E34_P2] E34_rank_ge_two

end RankDefinition

section TwoDescentRankBound

/-- The subgroup `2 A = { y + y | y ∈ A }` of any abelian group `A`. -/
private def dblSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := { x | ∃ y : A, x = y + y }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, by abel⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-y, by abel⟩

private lemma dblSubgroup_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) :
    Nat.card (A ⧸ dblSubgroup A) = Nat.card (B ⧸ dblSubgroup B) := by
  have he : AddSubgroup.map (e : A →+ B) (dblSubgroup A) = dblSubgroup B := by
    ext b
    change (∃ a : A, a ∈ dblSubgroup A ∧ e a = b) ↔ b ∈ dblSubgroup B
    constructor
    · rintro ⟨a, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, map_add e y y⟩
    · rintro ⟨y, rfl⟩
      refine ⟨e.symm y + e.symm y, ⟨e.symm y, rfl⟩, ?_⟩
      simp [map_add]
  let q : (A ⧸ dblSubgroup A) ≃+ (B ⧸ dblSubgroup B) :=
    QuotientAddGroup.congr (dblSubgroup A) (dblSubgroup B) e he
  exact Nat.card_congr q.toEquiv

private lemma dblSubgroup_prod_card {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    Nat.card ((A × B) ⧸ dblSubgroup (A × B)) =
      Nat.card (A ⧸ dblSubgroup A) * Nat.card (B ⧸ dblSubgroup B) := by
  let φ : A × B →+ (A ⧸ dblSubgroup A) × (B ⧸ dblSubgroup B) :=
    { toFun := fun p => (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hker : dblSubgroup (A × B) = φ.ker := by
    ext ⟨a, b⟩
    change (∃ p₀ : A × B, (a, b) = p₀ + p₀) ↔
      (QuotientAddGroup.mk (s := dblSubgroup A) a, QuotientAddGroup.mk (s := dblSubgroup B) b) = 0
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨⟨a₀, b₀⟩, h⟩
      obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h
      exact ⟨⟨a₀, ha⟩, ⟨b₀, hb⟩⟩
    · rintro ⟨⟨a₀, ha⟩, ⟨b₀, hb⟩⟩
      exact ⟨(a₀, b₀), Prod.ext ha hb⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨qa, qb⟩
    induction qa using QuotientAddGroup.induction_on with
    | H a =>
      induction qb using QuotientAddGroup.induction_on with
      | H b => exact ⟨(a, b), rfl⟩
  let e : ((A × B) ⧸ dblSubgroup (A × B)) ≃+ (A ⧸ dblSubgroup A) × (B ⧸ dblSubgroup B) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

private lemma card_quot_dblSubgroup_free (k : ℕ) :
    Nat.card ((Fin k →₀ ℤ) ⧸ dblSubgroup (Fin k →₀ ℤ)) = 2 ^ k := by
  rw [dblSubgroup_congr Finsupp.addEquivFunOnFinite]
  let ψ : (Fin k → ℤ) →+ (Fin k → ZMod 2) :=
    { toFun := fun v i => (v i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := fun _ _ => by ext i; simp }
  have hker : dblSubgroup (Fin k → ℤ) = ψ.ker := by
    ext v
    change (∃ u : Fin k → ℤ, v = u + u) ↔ (fun i => (v i : ZMod 2)) = 0
    rw [funext_iff]
    simp_rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨u, rfl⟩ i
      exact ⟨u i, by simp [two_mul]⟩
    · intro hdvd
      choose u hu using hdvd
      refine ⟨u, ?_⟩
      ext i
      change v i = u i + u i
      have hi : v i = 2 * u i := hu i
      omega
  have hsurj : Function.Surjective ψ := by
    intro w
    refine ⟨fun i => (w i).val, ?_⟩
    ext i
    simp [ψ]
  let e : ((Fin k → ℤ) ⧸ dblSubgroup (Fin k → ℤ)) ≃+ (Fin k → ZMod 2) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

private lemma card_quot_dblSubgroup_eq_card_two_torsion_finite (T : Type*) [AddCommGroup T]
    [Finite T] :
    Nat.card (T ⧸ dblSubgroup T) = Nat.card { v : T // v + v = 0 } := by
  let dbl : T →+ T :=
    { toFun := fun v => v + v
      map_zero' := zero_add 0
      map_add' := fun u v => by abel }
  have hrange : dbl.range = dblSubgroup T := by
    ext v
    change (∃ y : T, y + y = v) ↔ ∃ y : T, v = y + y
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
  have hker_card : Nat.card dbl.ker = Nat.card { v : T // v + v = 0 } := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h1 : Nat.card T = Nat.card (T ⧸ dbl.ker) * Nat.card dbl.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup dbl.ker
  have h2 : Nat.card T = Nat.card (T ⧸ dbl.range) * Nat.card dbl.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup dbl.range
  have hiso : Nat.card (T ⧸ dbl.ker) = Nat.card dbl.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange dbl).toEquiv
  have hpos : 0 < Nat.card dbl.range := Nat.card_pos
  have h1' : Nat.card T = Nat.card dbl.range * Nat.card dbl.ker := by
    rw [← hiso]
    exact h1
  have hmul : Nat.card dbl.ker * Nat.card dbl.range =
      Nat.card (T ⧸ dbl.range) * Nat.card dbl.range := by
    rw [mul_comm, ← h1', h2]
  have h_eq : Nat.card dbl.ker = Nat.card (T ⧸ dbl.range) := Nat.mul_right_cancel hpos hmul
  rw [← hrange, ← h_eq, hker_card]

private lemma card_two_torsion_free_prod {k : ℕ} {T : Type*} [AddCommGroup T] :
    Nat.card { p : (Fin k →₀ ℤ) × T // p + p = 0 } = Nat.card { v : T // v + v = 0 } := by
  let e : { p : (Fin k →₀ ℤ) × T // p + p = 0 } ≃ { v : T // v + v = 0 } :=
    { toFun := fun p => ⟨p.1.2, (Prod.ext_iff.mp p.2).2⟩
      invFun := fun v => ⟨(0, v.1), Prod.ext (zero_add 0) v.2⟩
      left_inv := by
        rintro ⟨⟨u, v⟩, hp⟩
        ext1
        refine Prod.ext ?_ rfl
        have hu : u + u = 0 := (Prod.ext_iff.mp hp).1
        ext i
        have hi : u i + u i = 0 := by simpa using congrFun (congrArg DFunLike.coe hu) i
        have hi0 : u i = 0 := by omega
        exact hi0.symm
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- **Exact structure-theorem formula for `|E_n(ℚ) / 2 E_n(ℚ)|`**:
for every nonzero integer `n`, `Nat.card (E_n(ℚ) ⧸ 2 E_n(ℚ)) = 4 * 2 ^ (mwRank n)`. -/
theorem card_quot_doubleSubgroup_eq (n : ℤ) (hn : n ≠ 0) :
    Nat.card ((En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ)) = 4 * 2 ^ (mwRank n) := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let G := (En (n : ℚ)).toAffine.Point
  have hfg : AddGroup.FG G := mordell_weil n hn
  obtain ⟨k, ι, fι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let F := Fin k →₀ ℤ
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  let : ∀ i : ι, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hT_fin : Finite T :=
    Finite.of_equiv _ (DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ e i))).symm.toEquiv
  have : Finite T := hT_fin
  have : Module.Finite ℤ F := Module.Finite.finsupp
  have : Module.Finite ℤ T := Module.Finite.of_finite
  have hrank : mwRank n = k := by
    rw [mwRank, f.toIntLinearEquiv.finrank_eq]
    have hF_rank : Module.finrank ℤ F = k := by
      simp [F]
    have hle1 : k ≤ Module.finrank ℤ (F × T) := by
      let b : Fin k → F × T := fun i => (Finsupp.single i 1, 0)
      have hb : LinearIndependent ℤ b := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc1 : (∑ j : Fin k, c j • Finsupp.single j (1 : ℤ)) = 0 := by
          have hc_fst := congrArg Prod.fst hc
          simp only [b, Prod.fst_sum] at hc_fst
          exact hc_fst
        have hci := congrFun (congrArg DFunLike.coe hc1) i
        simpa [Finsupp.single_apply] using hci
      simpa using hb.fintype_card_le_finrank
    have hle2 : Module.finrank ℤ (F × T) ≤ k := by
      have hrank_le : (Module.finrank ℤ (F × T) : Cardinal) ≤ Module.rank ℤ (F × T) := by
        rw [← Module.finrank_eq_rank]
      obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_rank hrank_le
      have hbf : LinearIndependent ℤ (fun i => (b i).1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        let t : T := ∑ j, c j • (b j).2
        have ht : IsOfFinAddOrder t := isOfFinAddOrder_of_finite t
        let m : ℤ := (addOrderOf t : ℤ)
        have hm0 : m ≠ 0 := Int.natCast_ne_zero.mpr ht.addOrderOf_pos.ne'
        have hsum0 : (∑ j, (m * c j) • b j) = 0 := by
          refine Prod.ext ?_ ?_
          · calc
              (∑ j, (m * c j) • b j).1 = ∑ j, (m * c j) • (b j).1 := by
                  simp [Prod.fst_sum]
              _ = m • ∑ j, c j • (b j).1 := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun j _ => (mul_smul m (c j) (b j).1)
              _ = 0 := by rw [hc, smul_zero]
          · calc
              (∑ j, (m * c j) • b j).2 = ∑ j, (m * c j) • (b j).2 := by
                  simp [Prod.snd_sum]
              _ = m • t := by
                  dsimp only [t]
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun j _ => (mul_smul m (c j) (b j).2)
              _ = 0 := by
                  dsimp only [m]
                  rw [natCast_zsmul]
                  exact addOrderOf_nsmul_eq_zero t
        have hmci := (Fintype.linearIndependent_iff.mp hb) (fun j => m * c j) hsum0 i
        exact (mul_eq_zero.mp hmci).resolve_left hm0
      simpa using hbf.fintype_card_le_finrank.trans_eq hF_rank
    exact le_antisymm hle2 hle1
  have htors_G : Nat.card { P : G // P + P = 0 } = 4 := En_two_torsion_card hnQ
  have htors_iso : Nat.card { P : G // P + P = 0 } = Nat.card { p : F × T // p + p = 0 } := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun P => ⟨f P.1, by rw [← map_add, P.2, map_zero]⟩
        invFun := fun q => ⟨f.symm q.1, by rw [← map_add, q.2, map_zero]⟩
        left_inv := fun P => Subtype.ext (f.symm_apply_apply P.1)
        right_inv := fun q => Subtype.ext (f.apply_symm_apply q.1) }
  have htors_T : Nat.card { v : T // v + v = 0 } = 4 := by
    rw [← card_two_torsion_free_prod (k := k) (T := T), ← htors_iso, htors_G]
  have hsub_eq : doubleSubgroup (n : ℚ) = dblSubgroup G := rfl
  rw [hsub_eq, dblSubgroup_congr f, dblSubgroup_prod_card, card_quot_dblSubgroup_free,
    card_quot_dblSubgroup_eq_card_two_torsion_finite T, htors_T, hrank, mul_comm]

/-- **2-Descent Rank Upper Bound**:
for every `n : ℤ` (`n ≠ 0`),
`4 * 2 ^ (mwRank n) ≤ Nat.card (Set.range (alphaHom n)) * Nat.card (Set.range (alphaDualHom n))`. -/
theorem two_pow_mwRank_mul_four_le (n : ℤ) (hn : n ≠ 0) :
    4 * 2 ^ (mwRank n) ≤
      Nat.card (Set.range (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) *
        Nat.card (Set.range (alphaDualHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) := by
  rw [← card_quot_doubleSubgroup_eq n hn]
  exact card_quot_doubleSubgroup_le n hn

/-- Immediate rank-0 criterion: if `|E_n(ℚ) / 2 E_n(ℚ)| ≤ 4` (`n ≠ 0`), then `mwRank n = 0`. -/
theorem mwRank_eq_zero_of_card_quot_le_four {n : ℤ} (hn : n ≠ 0)
    (h : Nat.card ((En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ)) ≤ 4) :
    mwRank n = 0 := by
  rw [card_quot_doubleSubgroup_eq n hn] at h
  have hpow : 2 ^ (mwRank n) ≤ 1 := by omega
  by_contra hne
  have h2 : 2 ≤ 2 ^ (mwRank n) := Nat.le_self_pow hne 2
  omega

end TwoDescentRankBound

end Bsd389a1
