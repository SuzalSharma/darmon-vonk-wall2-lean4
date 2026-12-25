import Bsd389a1.ExactRankOneCurves
import Bsd389a1.RankThreeCurveE1254

/-!
# Exact Mordell-Weil Rank 3 for `E_1254`

Proves the general `q ≡ 3 (mod 4)` dual-descent obstruction lemma
`no_primitive_sol_dual_of_prime_mod_four_eq_three` together with the squarefree odd-support
decomposition `dual_sqClass_oddSupport_equation`. Combining this with `no_primitive_sol_mod16`
for `p = 2` shows `alphaDualHom 1254 = 0`, which pairs with `card_range_alphaHom_le` (`≤ 32`)
and `mwRank_1254_ge_three` to give the exact rank theorem:
- `mwRank_1254_eq_three : mwRank 1254 = 3`
-/

namespace Bsd389a1

open WeierstrassCurve

section PrimeModFourEqThreeObstruction

private lemma zmod_sq_add_sq_eq_zero_of_mod_four_eq_three {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (x y : ZMod q) (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow two_ne_zero, add_zero] at h
    exact ⟨sq_eq_zero_iff.mp h, rfl⟩
  · exfalso
    set u : ZMod q := x * y⁻¹
    have hu2 : u ^ 2 = -1 := by
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      calc u ^ 2 = x ^ 2 * (y ^ 2)⁻¹ := by dsimp only [u]; ring
        _ = (-(y ^ 2)) * (y ^ 2)⁻¹ := by rw [add_eq_zero_iff_eq_neg.mp h]
        _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hy2]
    have hq_ne2 : q ≠ 2 := by omega
    have hneg1_ne0 : (-1 : ZMod q) ≠ 0 := by
      intro h0
      have h10 : (1 : ZMod q) = 0 := neg_eq_zero.mp h0
      have hd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa only [Nat.cast_one] using h10)
      exact hq.not_dvd_one hd
    have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_pow two_ne_zero] at hu2
      exact hneg1_ne0 hu2.symm
    have hflt : u ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
    have hq_odd : q - 1 = 2 * (2 * (q / 4) + 1) := by omega
    have hpow : u ^ (q - 1) = -1 := by
      rw [hq_odd, pow_mul, hu2, Odd.neg_one_pow ⟨q / 4, rfl⟩]
    have h1_neg1 : (1 : ZMod q) = -1 := hflt.symm.trans hpow
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h1_neg1
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)

/-- General dual-descent obstruction for any prime `q ≡ 3 (mod 4)` dividing squarefree `n` once. -/
theorem no_primitive_sol_dual_of_prime_mod_four_eq_three
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    {n d c W U V : ℤ} (hqn : (q : ℤ) ∣ n) (hqn2 : ¬ (q : ℤ) ^ 2 ∣ n)
    (hdq : (q : ℤ) ∣ d) (hcq : (q : ℤ) ∣ c) (hdc : d * c = 4 * n ^ 2)
    (hcop : IsCoprime U V) (heq : W ^ 2 = d * U ^ 4 + c * V ^ 4) : False := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨m, rfl⟩ := hqn
  obtain ⟨d₀, rfl⟩ := hdq
  obtain ⟨c₀, rfl⟩ := hcq
  have hqm : ¬ (q : ℤ) ∣ m := fun hm => hqn2 (by rw [pow_two]; exact mul_dvd_mul_left (q : ℤ) hm)
  have hq_ndvd2 : ¬ (q : ℤ) ∣ 2 := by
    intro h2
    have h2N : q ∣ 2 := Int.natCast_dvd.mp h2
    have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2N
    omega
  have hq_ndvd_2m : ¬ (q : ℤ) ∣ 2 * m := by
    intro h2m
    rcases hqZ.dvd_or_dvd h2m with h2 | hm
    · exact hq_ndvd2 h2
    · exact hqm hm
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hd0c0 : d₀ * c₀ = (2 * m) ^ 2 := by
    have hq2_ne : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    apply mul_left_cancel₀ hq2_ne
    calc (q : ℤ) ^ 2 * (d₀ * c₀) = ((q : ℤ) * d₀) * ((q : ℤ) * c₀) := by ring
      _ = 4 * ((q : ℤ) * m) ^ 2 := hdc
      _ = (q : ℤ) ^ 2 * (2 * m) ^ 2 := by ring
  have hq_ndvd_d0 : ¬ (q : ℤ) ∣ d₀ := by
    intro hd
    have : (q : ℤ) ∣ (2 * m) ^ 2 := hd0c0 ▸ dvd_mul_of_dvd_left hd c₀
    exact hq_ndvd_2m (hqZ.dvd_of_dvd_pow this)
  have hW_dvd : (q : ℤ) ∣ W ^ 2 := ⟨d₀ * U ^ 4 + c₀ * V ^ 4, by rw [heq]; ring⟩
  obtain ⟨W₁, hW₁⟩ := hqZ.dvd_of_dvd_pow hW_dvd
  have heq1 : (q : ℤ) * W₁ ^ 2 = d₀ * U ^ 4 + c₀ * V ^ 4 := by
    apply mul_left_cancel₀ hq0
    calc (q : ℤ) * ((q : ℤ) * W₁ ^ 2) = W ^ 2 := by rw [hW₁]; ring
      _ = (q : ℤ) * d₀ * U ^ 4 + (q : ℤ) * c₀ * V ^ 4 := heq
      _ = (q : ℤ) * (d₀ * U ^ 4 + c₀ * V ^ 4) := by ring
  have hmul_d0 : (d₀ * U ^ 2) ^ 2 + (2 * m * V ^ 2) ^ 2 = (q : ℤ) * (d₀ * W₁ ^ 2) := by
    calc (d₀ * U ^ 2) ^ 2 + (2 * m * V ^ 2) ^ 2
        = d₀ * (d₀ * U ^ 4) + (d₀ * c₀) * V ^ 4 := by rw [hd0c0]; ring
      _ = d₀ * (d₀ * U ^ 4 + c₀ * V ^ 4) := by ring
      _ = d₀ * ((q : ℤ) * W₁ ^ 2) := by rw [heq1]
      _ = (q : ℤ) * (d₀ * W₁ ^ 2) := by ring
  have hz := congrArg (Int.cast : ℤ → ZMod q) hmul_d0
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul] at hz
  obtain ⟨hx0, hy0⟩ := zmod_sq_add_sq_eq_zero_of_mod_four_eq_three hq hq4 _ _ hz
  have hqdU2 : (q : ℤ) ∣ d₀ * U ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by simpa using hx0)
  have hq2mV2 : (q : ℤ) ∣ 2 * m * V ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (by simpa using hy0)
  have hqU : (q : ℤ) ∣ U := by
    rcases hqZ.dvd_or_dvd hqdU2 with hd | hU2
    · exact absurd hd hq_ndvd_d0
    · exact hqZ.dvd_of_dvd_pow hU2
  have hqV : (q : ℤ) ∣ V := by
    rcases hqZ.dvd_or_dvd hq2mV2 with h2m | hV2
    · exact absurd h2m hq_ndvd_2m
    · exact hqZ.dvd_of_dvd_pow hV2
  have hunit : IsUnit (q : ℤ) := hcop.isUnit_of_dvd' hqU hqV
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

theorem prime_dvd_cofactor_of_dvd_sqfree {q : ℕ} (hq : q.Prime)
    {n d c : ℤ} (hqn : (q : ℤ) ∣ n) (hqn2 : ¬ (q : ℤ) ^ 2 ∣ n)
    (hdn : d ∣ n) (hqd : (q : ℤ) ∣ d) (hdc : d * c = 4 * n ^ 2) : (q : ℤ) ∣ c := by
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨m, rfl⟩ := hqn
  obtain ⟨d₀, rfl⟩ := hqd
  have hq_ndvd_d0 : ¬ (q : ℤ) ∣ d₀ := by
    intro hd₀
    have : (q : ℤ) ^ 2 ∣ (q : ℤ) * m := dvd_trans (by rw [pow_two]; exact mul_dvd_mul_left _ hd₀) hdn
    exact hqn2 this
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hdiv : (q : ℤ) ∣ d₀ * c := by
    refine ⟨4 * m ^ 2, ?_⟩
    apply mul_left_cancel₀ hq0
    calc (q : ℤ) * (d₀ * c) = ((q : ℤ) * d₀) * c := by ring
      _ = 4 * ((q : ℤ) * m) ^ 2 := hdc
      _ = (q : ℤ) * ((q : ℤ) * (4 * m ^ 2)) := by ring
  rcases hqZ.dvd_or_dvd hdiv with hd0 | hc
  · exact absurd hd0 hq_ndvd_d0
  · exact hc

end PrimeModFourEqThreeObstruction

section SquarefreeOddSupportDecomposition

/-- Product of all primes `p ∈ S` dividing `a` to an odd `p`-adic valuation. -/
noncomputable def oddSupportProd (S : Finset ℕ) (a : ℚ) : ℕ :=
  ∏ p ∈ S, if Even (padicValRat p a) then 1 else p

lemma oddSupportProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℚ) :
    0 < oddSupportProd S a := by
  unfold oddSupportProd
  refine Finset.prod_pos fun p hp => ?_
  split_ifs
  · exact one_pos
  · exact (hS p hp).pos

lemma oddSupportProd_dvd_prod (S : Finset ℕ) (a : ℚ) :
    oddSupportProd S a ∣ ∏ p ∈ S, p := by
  unfold oddSupportProd
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  split_ifs
  · exact one_dvd p
  · exact dvd_rfl

private lemma prime_dvd_finset_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q : ℕ} (hq : q.Prime) : q ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, hq.dvd_mul, ih]
      simp [Finset.mem_insert]

lemma prime_dvd_oddSupportProd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℚ)
    {q : ℕ} (hq : q.Prime) :
    q ∣ oddSupportProd S a ↔ q ∈ S ∧ ¬ Even (padicValRat q a) := by
  unfold oddSupportProd
  rw [prime_dvd_finset_prod_iff S _ hq]
  constructor
  · rintro ⟨p, hp, hdvd⟩
    by_cases hev : Even (padicValRat p a)
    · rw [if_pos hev] at hdvd
      exact absurd hdvd hq.not_dvd_one
    · simp only [hev, ↓reduceIte] at hdvd
      have hqp := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hdvd
      subst hqp
      exact ⟨hp, hev⟩
  · rintro ⟨hqS, hodd⟩
    exact ⟨q, hqS, by simp [hodd]⟩

lemma oddSupportProd_int_dvd_of_dvd_sq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a : ℚ) :
    ∀ k : ℤ, ((oddSupportProd S a : ℕ) : ℤ) ∣ k ^ 2 → ((oddSupportProd S a : ℕ) : ℤ) ∣ k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro k _
      simp [oddSupportProd]
  | @insert p s hp_not ih =>
      have hp : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hsplit : oddSupportProd (insert p s) a =
          (if Even (padicValRat p a) then 1 else p) * oddSupportProd s a := by
        simp [oddSupportProd, Finset.prod_insert hp_not]
      intro k hk
      rw [hsplit, Nat.cast_mul] at hk ⊢
      have hleft : ((if Even (padicValRat p a) then 1 else p : ℕ) : ℤ) ∣ k := by
        by_cases hev : Even (padicValRat p a)
        · simp [hev]
        · simp only [hev, ↓reduceIte] at hk ⊢
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          exact hpZ.dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) hk)
      have hright : ((oddSupportProd s a : ℕ) : ℤ) ∣ k :=
        ih hs k (dvd_trans (dvd_mul_left _ _) hk)
      have hcop : IsCoprime ((if Even (padicValRat p a) then 1 else p : ℕ) : ℤ)
          ((oddSupportProd s a : ℕ) : ℤ) := by
        by_cases hev : Even (padicValRat p a)
        · simp only [hev, ↓reduceIte, Nat.cast_one]
          exact isCoprime_one_left
        · simp only [hev, ↓reduceIte]
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
          exact hp.coprime_iff_not_dvd.mpr fun hd =>
            hp_not ((prime_dvd_oddSupportProd_iff hs a hp).mp hd).1
      exact hcop.mul_dvd hleft hright

theorem dual_sqClass_oddSupport_equation {n : ℤ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ Q : (EnDual (n : ℚ)).toAffine.Point, ∀ p : ℕ, p.Prime → p ∉ S →
      Even (padicValRat p (alphaDual (n : ℚ) Q)))
    (Q : (EnDual (n : ℚ)).toAffine.Point) :
    ∃ r : ℚ, r ≠ 0 ∧ alphaDual (n : ℚ) Q = (oddSupportProd S (alphaDual (n : ℚ) Q) : ℚ) * r ^ 2 := by
  classical
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let a : ℚ := alphaDual (n : ℚ) Q
  let d : ℕ := oddSupportProd S a
  have ha_pos : 0 < a := alphaDual_pos (n : ℚ) hnQ Q
  have ha0 : a ≠ 0 := ha_pos.ne'
  have hd_pos : 0 < d := oddSupportProd_pos hS a
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let u : ℚˣ := Units.mk0 ((d : ℚ)⁻¹ * a) (mul_ne_zero (inv_ne_zero hd0) ha0)
  have hu_pos : 0 < (u : ℚ) := mul_pos (inv_pos.mpr (by exact_mod_cast hd_pos)) ha_pos
  have hu_even : ∀ p : ℕ, p.Prime → Even (padicValRat p (u : ℚ)) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    change Even (padicValRat p ((d : ℚ)⁻¹ * a))
    rw [padicValRat.mul (inv_ne_zero hd0) ha0, padicValRat.inv]
    by_cases hmem : p ∈ S ∧ ¬ Even (padicValRat p a)
    · have hpS : p ∈ S := hmem.1
      have hodd : ¬ Even (padicValRat p a) := hmem.2
      let rest : ℕ := ∏ x ∈ S.erase p, if Even (padicValRat x a) then 1 else x
      have hd_eq : d = p * rest := by
        dsimp only [d, oddSupportProd, rest]
        rw [← Finset.mul_prod_erase S _ hpS]
        simp [hodd]
      have hp_ndvd_rest : ¬ (p : ℤ) ∣ (rest : ℤ) := by
        intro hdvd
        have hdN : p ∣ rest := Int.natCast_dvd.mp hdvd
        dsimp only [rest] at hdN
        rw [prime_dvd_finset_prod_iff (S.erase p) _ hp] at hdN
        rcases hdN with ⟨x, hx, hpx⟩
        by_cases hx_ev : Even (padicValRat x a)
        · rw [if_pos hx_ev] at hpx
          exact hp.not_dvd_one hpx
        · simp only [hx_ev, ↓reduceIte] at hpx
          have hxp := (Nat.prime_dvd_prime_iff_eq hp (hS x (Finset.mem_of_mem_erase hx))).mp hpx
          exact (Finset.ne_of_mem_erase hx) hxp.symm
      have hrest0 : (rest : ℚ) ≠ 0 := by
        intro h0
        apply hp_ndvd_rest
        have : rest = 0 := by exact_mod_cast h0
        simp [this]
      have hv_d : padicValRat p (d : ℚ) = 1 := by
        rw [hd_eq, Nat.cast_mul, padicValRat.mul (by exact_mod_cast hp.ne_zero) hrest0]
        have hv1 : padicValRat p (p : ℚ) = 1 := padicValRat_prime_self' hp
        have hv0 : padicValRat p (rest : ℚ) = 0 := by
          simpa using padicValRat_int_zero_of_not_dvd' hp hp_ndvd_rest
        rw [hv1, hv0, add_zero]
      rw [hv_d]
      rw [Int.not_even_iff_odd] at hodd
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    · have hp_ndvd : ¬ p ∣ d := by
        rw [prime_dvd_oddSupportProd_iff hS a hp]
        exact hmem
      have hp_ndvdZ : ¬ (p : ℤ) ∣ (d : ℤ) := fun hd => hp_ndvd (Int.natCast_dvd.mp hd)
      have hv_d : padicValRat p (d : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hp hp_ndvdZ
      rw [hv_d, neg_zero, zero_add]
      by_cases hpS : p ∈ S
      · by_contra hodd
        exact hmem ⟨hpS, hodd⟩
      · exact hsupp Q p hp hpS
  obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hu_pos.le, hu_even⟩
  have hr0 : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact u.ne_zero hr
  refine ⟨r, hr0, ?_⟩
  have hu_eq : (d : ℚ)⁻¹ * a = r * r := hr
  calc a = (d : ℚ) * ((d : ℚ)⁻¹ * a) := by field_simp [hd0]
    _ = (d : ℚ) * (r * r) := by rw [hu_eq]
    _ = (d : ℚ) * r ^ 2 := by ring

end SquarefreeOddSupportDecomposition

section ExactRank1254

private lemma alphaHom_1254_mem_Q_S_2 (P : (En (1254 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (1254 : ℚ) ≠ 0) P).toMul ∈ Q_S_2 ({2, 3, 11, 19} : Finset ℕ) := by
  have hp11 : Nat.Prime 11 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hmem := alphaHom_mem_Q_S_2 (n := 1254) (by norm_num) P
  intro p hp hpT
  apply hmem p hp
  intro hpS
  rw [supportPrimes, Nat.mem_primeFactors] at hpS
  have hdvd : p ∣ 2 ^ 2 * 3 * 11 * 19 := by simpa using hpS.2.1
  rcases hp.dvd_mul.mp hdvd with h2311 | h19d
  · rcases hp.dvd_mul.mp h2311 with h23 | h11d
    · rcases hp.dvd_mul.mp h23 with h2d | h3d
      · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d)
        exact hpT (by subst hp2; simp)
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d
        exact hpT (by subst hp3; simp)
    · have hp11' := (Nat.prime_dvd_prime_iff_eq hp hp11).mp h11d
      exact hpT (by subst hp11'; simp)
  · have hp19' := (Nat.prime_dvd_prime_iff_eq hp hp19).mp h19d
    exact hpT (by subst hp19'; simp)

theorem alphaDualHom_1254_eq_zero (Q : (EnDual (1254 : ℚ)).toAffine.Point) :
    alphaDualHom (by norm_num : (1254 : ℚ) ≠ 0) Q = 0 := by
  let S : Finset ℕ := {2, 3, 11, 19}
  have hp11 : Nat.Prime 11 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact hp11
    · exact hp19
  have hsupp : ∀ Q' : (EnDual (1254 : ℚ)).toAffine.Point, ∀ p : ℕ, p.Prime → p ∉ S →
      Even (padicValRat p (alphaDual 1254 Q')) := by
    intro Q' p hp hpS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 1254) (by norm_num) Q'
    have hp_supp : p ∉ supportPrimes 1254 := by
      intro hsup
      apply hpS
      rw [supportPrimes, Nat.mem_primeFactors] at hsup
      have hdvd : p ∣ 2 ^ 2 * 3 * 11 * 19 := by simpa using hsup.2.1
      rcases hp.dvd_mul.mp hdvd with h2311 | h19d
      · rcases hp.dvd_mul.mp h2311 with h23 | h11d
        · rcases hp.dvd_mul.mp h23 with h2d | h3d
          · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2d)]; simp [S]
          · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d]; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hp hp11).mp h11d]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hp hp19).mp h19d]; simp [S]
    have hpar := hmem p hp hp_supp
    change padicParity p (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hp, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 1254) (by norm_num) S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual 1254 Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd_1254 : d ∣ 1254 := by
    simpa [S] using oddSupportProd_dvd_prod S (alphaDual 1254 Q)
  by_cases hd1 : d = 1
  · have hpos : 0 < alphaDual 1254 Q := alphaDual_pos 1254 (by norm_num) Q
    have hall : ∀ p : ℕ, p.Prime → Even (padicValRat p (alphaDual 1254 Q)) := by
      intro p hp
      have ha_r : alphaDual 1254 Q = r ^ 2 := by
        simpa [d, hd1] using ha_eq
      rw [ha_r]
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.pow]
      push_cast
      exact ⟨padicValRat p r, two_mul _⟩
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alphaDual 1254 Q) _)) = 0
    rw [sqClass_eq_one_of_pos_even' hpos (by simpa using hall)]
    rfl
  · exfalso
    have hd_gt1 : 1 < d := lt_of_le_of_ne hd_pos (Ne.symm hd1)
    obtain ⟨q, hq_prime, hq_dvd_d⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
    have hnot_one : 1 = (d : ℚ) * r ^ 2 → False := by
      intro h1
      have hlt := congrArg (padicValRat q) h1
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨m, hm_eq⟩ := id hq_dvd_d
      have hq_ndvd_m : ¬ (q : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
        have hq2_1254 : q ^ 2 ∣ 1254 := dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN)
          hd_dvd_1254
        have hq_1254 : q ∣ 1254 := dvd_trans hq_dvd_d hd_dvd_1254
        have hq_cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 19 := by
          have : q ∣ 2 * 3 * 11 * 19 := by simpa using hq_1254
          rcases hq_prime.dvd_mul.mp this with h2311 | h19d
          · rcases hq_prime.dvd_mul.mp h2311 with h23 | h11d
            · rcases hq_prime.dvd_mul.mp h23 with h2d | h3d
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2d)
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp h3d))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp11).mp h11d)))
          · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime hp19).mp h19d)))
        rcases hq_cases with rfl | rfl | rfl | rfl <;> norm_num at hq2_1254
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq
        omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hvm : padicValRat q (m : ℚ) = 0 := by
        simpa using padicValRat_int_zero_of_not_dvd' hq_prime hq_ndvd_m
      rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by
            rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast hq_prime.ne_zero)
            (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' hq_prime,
          hvm,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt
      omega
    rcases Q with _ | ⟨X, Y, hns⟩
    · rw [show (Affine.Point.zero : (EnDual (1254 : ℚ)).toAffine.Point) = 0 from rfl,
          alphaDual_zero] at ha_eq
      exact hnot_one ha_eq
    · by_cases hX : X = 0
      · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one ha_eq
      · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
          simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
        have hcurve := (EnDual_equation_iff 1254 X Y).mp hns.1
        obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd_1254 (show 1254 ∣ 4 * 1254 ^ 2 by norm_num)
        have hdc : (d : ℤ) * (cN : ℤ) = 4 * 1254 ^ 2 := by exact_mod_cast hcN.symm
        obtain ⟨W, U, V, hcop, heq⟩ :=
          dual_sqClass_int_equation' (n := 1254) (d := d) (c := cN)
            (by exact_mod_cast hd_pos.ne') hdc
            (oddSupportProd_int_dvd_of_dvd_sq S hS _)
            hX hcurve hr0 ha_eq'
        have hq_cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 19 := by
          have : q ∣ 2 * 3 * 11 * 19 := by simpa using dvd_trans hq_dvd_d hd_dvd_1254
          rcases hq_prime.dvd_mul.mp this with h2311 | h19d
          · rcases hq_prime.dvd_mul.mp h2311 with h23 | h11d
            · rcases hq_prime.dvd_mul.mp h23 with h2d | h3d
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2d)
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp h3d))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp11).mp h11d)))
          · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime hp19).mp h19d)))
        rcases hq_cases with rfl | rfl | rfl | rfl
        · -- q = 2: mod 16 obstruction
          have hd_mod4 : (d : ℤ) % 4 = 2 := by
            have h2d : 2 ∣ d := hq_dvd_d
            have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd_1254) (by norm_num)
            omega
          have hc_mod16 : (cN : ℤ) % 16 = 8 := by
            obtain ⟨d₁, hd₁⟩ := id hq_dvd_d
            have hd1_odd : d₁ % 2 = 1 := by
              have h4ndvd : ¬ 4 ∣ d := fun h4 => absurd (dvd_trans h4 hd_dvd_1254) (by norm_num)
              omega
            have hcN_eq : d₁ * cN = 8 * 627 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 2 ≠ 0) (by
                calc 2 * (d₁ * cN) = d * cN := by rw [hd₁]; ring
                  _ = 4 * 1254 ^ 2 := hcN.symm
                  _ = 2 * (8 * 627 ^ 2) := by norm_num)
            have hcop2 : Nat.Coprime 2 d₁ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
            have h8c : 8 ∣ cN :=
              (hcop2.pow_left 3).dvd_of_dvd_mul_left ⟨627 ^ 2, by simpa using hcN_eq⟩
            obtain ⟨c₁, hc₁⟩ := h8c
            have hc1_eq : d₁ * c₁ = 627 ^ 2 :=
              mul_left_cancel₀ (by norm_num : 8 ≠ 0) (by
                calc 8 * (d₁ * c₁) = d₁ * (8 * c₁) := by ring
                  _ = d₁ * cN := by rw [hc₁]
                  _ = 8 * 627 ^ 2 := hcN_eq)
            have hc1_odd : c₁ % 2 = 1 := by
              have hmod := congrArg (· % 2) hc1_eq
              simp [Nat.mul_mod, hd1_odd] at hmod
              omega
            rw [hc₁]; omega
          exact no_primitive_sol_mod16 hd_mod4 hc_mod16 hcop heq
        · -- q = 3: q ≡ 3 (mod 4) obstruction
          have hd3 : (3 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have hc3 : (3 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree Nat.prime_three (by norm_num) (by norm_num)
              (by exact_mod_cast hd_dvd_1254) hd3 hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three Nat.prime_three (by decide)
            (by norm_num) (by norm_num) hd3 hc3 hdc hcop heq
        · -- q = 11: q ≡ 3 (mod 4) obstruction
          have hd11 : (11 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have hc11 : (11 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree hp11 (by norm_num) (by norm_num)
              (by exact_mod_cast hd_dvd_1254) hd11 hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp11 (by decide)
            (by norm_num) (by norm_num) hd11 hc11 hdc hcop heq
        · -- q = 19: q ≡ 3 (mod 4) obstruction
          have hd19 : (19 : ℤ) ∣ (d : ℤ) := by exact_mod_cast hq_dvd_d
          have hc19 : (19 : ℤ) ∣ (cN : ℤ) :=
            prime_dvd_cofactor_of_dvd_sqfree hp19 (by norm_num) (by norm_num)
              (by exact_mod_cast hd_dvd_1254) hd19 hdc
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hp19 (by decide)
            (by norm_num) (by norm_num) hd19 hc19 hdc hcop heq

/-- Exact Mordell-Weil rank of `E_1254 : y^2 = x^3 - 1254^2 x` is `3`. -/
theorem mwRank_1254_eq_three : mwRank 1254 = 3 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (1254 : ℚ) ≠ 0))) ≤ 32 := by
    have hcard : ({2, 3, 11, 19} : Finset ℕ).card = 4 := by decide
    have hle := card_range_alphaHom_le (n := 1254) (by norm_num) {2, 3, 11, 19}
      alphaHom_1254_mem_Q_S_2
    rw [hcard] at hle
    simpa using hle
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (1254 : ℚ) ≠ 0))) ≤ 1 := by
    let f : Set.range (alphaDualHom (by norm_num : (1254 : ℚ) ≠ 0)) → Unit := fun _ => ()
    have hf : Function.Injective f := by
      rintro ⟨y₁, Q₁, rfl⟩ ⟨y₂, Q₂, rfl⟩ _
      exact Subtype.ext ((alphaDualHom_1254_eq_zero Q₁).trans (alphaDualHom_1254_eq_zero Q₂).symm)
    simpa using Nat.card_le_card_of_injective f hf
  have hbound : 4 * 2 ^ mwRank 1254 ≤ 32 := by
    calc 4 * 2 ^ mwRank 1254
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (1254 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (1254 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 1254 (by norm_num)
      _ ≤ 32 * 1 := Nat.mul_le_mul h1 h2
      _ = 32 := by norm_num
  have hle : mwRank 1254 ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ mwRank 1254 := by omega
    have h16 : 16 ≤ 2 ^ mwRank 1254 := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ mwRank 1254 := Nat.pow_le_pow_right (by norm_num) hge4
    omega
  exact Nat.le_antisymm hle mwRank_1254_ge_three

end ExactRank1254

end Bsd389a1
