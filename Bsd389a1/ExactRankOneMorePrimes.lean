import Bsd389a1.InfiniteRankOneUpperBounds
import Bsd389a1.TamagawaAndLocalBsd
import Bsd389a1.CongruentNumberEquivalence

/-!
# Exact Rank-1 Congruent Primes (`p = 13, 23, 29, 31`)

Combines the universal rank upper bounds (`mwRank_prime_mod_eight_eq_five_le_one`,
`mwRank_prime_mod_eight_eq_seven_le_one`) with explicit rational generators
of infinite order (`y ≠ 0`) to prove:
- `mwRank_13_eq_one` and `isCongruentNumber_13`
- `mwRank_23_eq_one` and `isCongruentNumber_23`
- `mwRank_29_eq_one` and `isCongruentNumber_29`
- `mwRank_31_eq_one` and `isCongruentNumber_31`
-/

namespace Bsd389a1

open WeierstrassCurve

section ExactRankOneMorePrimes

private lemma mwRank_ge_one_and_congruent_of_point
    (n : ℕ) (hn : n ≠ 0) {x y : ℚ}
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    1 ≤ mwRank n ∧ IsCongruentNumber n := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  let P : (En (n : ℚ)).toAffine.Point := .some x y (En_nonsingular_of_eq hnQ hcurve)
  have hP2 : P + P ≠ 0 := by
    intro h0
    have hneg : P = -P := eq_neg_of_add_eq_zero_left h0
    have hy_eq : y = (En (n : ℚ)).toAffine.negY x y := by
      have hY := congrArg (fun Q : (En (n : ℚ)).toAffine.Point =>
        match Q with | .zero => 0 | .some _ y' _ => y') hneg
      simpa [P] using hY
    have hy_neg : y = -y := by
      simpa [En, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY] using hy_eq
    exact hy (by linarith)
  have hnot_tor : P ∉ AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point) := fun htor =>
    hP2 (En_torsion_eq_two_torsion hn P htor)
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
    by_contra hc0
    apply hnot_tor
    rw [AddCommGroup.mem_torsion]
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(c 0).natAbs, Int.natAbs_pos.mpr hc0, by
      rcases Int.natAbs_eq (c 0) with hpos | hneg
      · have h1 : ((c 0).natAbs : ℤ) • P = 0 := by rw [← hpos]; exact hc
        simpa using h1
      · have h1 : -(((c 0).natAbs : ℤ) • P) = 0 := by rw [← neg_smul, ← hneg]; exact hc
        have h2 : ((c 0).natAbs : ℤ) • P = 0 := neg_eq_zero.mp h1
        simpa using h2⟩
  have hge : 1 ≤ mwRank n := by
    simpa using mwRank_ge_of_linearIndependent (n := n) hnZ (fun _ => P) hli
  have hcong : IsCongruentNumber n := by
    rw [congruent_iff_exists_non_two_torsion (n : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero hn)]
    exact ⟨P, hP2⟩
  exact ⟨hge, hcong⟩

private lemma E13_ge_one_and_congruent : 1 ≤ mwRank 13 ∧ IsCongruentNumber 13 :=
  mwRank_ge_one_and_congruent_of_point 13 (by norm_num)
    (x := -36 / 25) (y := 1938 / 125) (by norm_num) (by norm_num)

theorem mwRank_13_eq_one : mwRank 13 = 1 :=
  le_antisymm (mwRank_prime_mod_eight_eq_five_le_one 13 (by decide) (by decide))
    E13_ge_one_and_congruent.1

theorem isCongruentNumber_13 : IsCongruentNumber 13 :=
  E13_ge_one_and_congruent.2

private lemma E23_ge_one_and_congruent : 1 ≤ mwRank 23 ∧ IsCongruentNumber 23 :=
  mwRank_ge_one_and_congruent_of_point 23 (by norm_num)
    (x := 42025 / 289) (y := 8506680 / 4913) (by norm_num) (by norm_num)

theorem mwRank_23_eq_one : mwRank 23 = 1 :=
  le_antisymm (mwRank_prime_mod_eight_eq_seven_le_one 23 (by decide) (by decide))
    E23_ge_one_and_congruent.1

theorem isCongruentNumber_23 : IsCongruentNumber 23 :=
  E23_ge_one_and_congruent.2

private lemma E29_ge_one_and_congruent : 1 ≤ mwRank 29 ∧ IsCongruentNumber 29 :=
  mwRank_ge_one_and_congruent_of_point 29 (by norm_num)
    (x := 284229) (y := 151531380) (by norm_num) (by norm_num)

theorem mwRank_29_eq_one : mwRank 29 = 1 :=
  le_antisymm (mwRank_prime_mod_eight_eq_five_le_one 29 (by decide) (by decide))
    E29_ge_one_and_congruent.1

theorem isCongruentNumber_29 : IsCongruentNumber 29 :=
  E29_ge_one_and_congruent.2

private lemma E31_ge_one_and_congruent : 1 ≤ mwRank 31 ∧ IsCongruentNumber 31 :=
  mwRank_ge_one_and_congruent_of_point 31 (by norm_num)
    (x := 1681 / 49) (y := 29520 / 343) (by norm_num) (by norm_num)

theorem mwRank_31_eq_one : mwRank 31 = 1 :=
  le_antisymm (mwRank_prime_mod_eight_eq_seven_le_one 31 (by decide) (by decide))
    E31_ge_one_and_congruent.1

theorem isCongruentNumber_31 : IsCongruentNumber 31 :=
  E31_ge_one_and_congruent.2

end ExactRankOneMorePrimes

end Bsd389a1
