import Bsd389a1.ExactRankThreeE1254
import Bsd389a1.ExactRankFourCurve
import Bsd389a1.SelmerGroupAndSha

/-!
# Exact Rank-5 Congruent Number Curve (`n = 48272239 = 23 · 31 · 79 · 857`)

Proves:
- `mwRank_48272239_eq_five : mwRank 48272239 = 5`
- `isCongruentNumber_48272239 : IsCongruentNumber 48272239`
- `twoIsogenyShaBound_48272239_eq_one : twoIsogenyShaBound 48272239 32 4 = 1`
-/

namespace Bsd389a1

open WeierstrassCurve

section ExactRankFiveCurve

def E48272239_P1 : (En (48272239 : ℚ)).toAffine.Point :=
  .some (7802382529 / 64) (632864020739295 / 512)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E48272239_P2 : (En (48272239 : ℚ)).toAffine.Point :=
  .some (-2367506207 / 144) (-318003091891793 / 1728)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E48272239_P3 : (En (48272239 : ℚ)).toAffine.Point :=
  .some (-21616933609 / 1369) (-9181708658384880 / 50653)
    (En_nonsingular_of_eq (by norm_num) (by norm_num))

def E48272239_Q1 : (EnDual (48272239 : ℚ)).toAffine.Point :=
  .some (453353 / 16) (1040077465717 / 64)
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E48272239_Q2 : (EnDual (48272239 : ℚ)).toAffine.Point :=
  .some (20294584434 / 121) (3335904947099820 / 1331)
    (EnDual_nonsingular_of_eq (by norm_num) (by norm_num))

def E48272239_P4 : (En (48272239 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_Q1

def E48272239_P5 : (En (48272239 : ℚ)).toAffine.Point :=
  phiHatPoint (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_Q2

private lemma E48272239_alphaHom_P1 :
    alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P1 =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (611041 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (48272239 : ℚ) E48272239_P1 = 7802382529 / 64 := by
    simpa [E48272239_P1] using alpha_some_ne_zero (n := (48272239 : ℚ))
      (x := 7802382529 / 64) (y := 632864020739295 / 512) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]
  exact ⟨113 / 8, by norm_num, by norm_num⟩

private lemma E48272239_alphaHom_P2 :
    alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P2 =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (-67703 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (48272239 : ℚ) E48272239_P2 = -2367506207 / 144 := by
    simpa [E48272239_P2] using alpha_some_ne_zero (n := (48272239 : ℚ))
      (x := -2367506207 / 144) (y := -318003091891793 / 1728) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]
  exact ⟨187 / 12, by norm_num, by norm_num⟩

private lemma E48272239_alphaHom_P3 :
    alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P3 =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (-2449 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  have ha : alpha (48272239 : ℚ) E48272239_P3 = -21616933609 / 1369 := by
    simpa [E48272239_P3] using alpha_some_ne_zero (n := (48272239 : ℚ))
      (x := -21616933609 / 1369) (y := -9181708658384880 / 50653) (by norm_num)
      (En_nonsingular_of_eq (by norm_num) (by norm_num))
  rw [ha]
  exact ⟨2971 / 37, by norm_num, by norm_num⟩

private lemma E48272239_alphaHom_P4 :
    alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P4 = 0 := by
  rw [alphaHom_eq_zero_iff]
  dsimp only [E48272239_P4, E48272239_Q1, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · rw [alpha_some_ne_zero (by unfold phiHatX; norm_num)]
    refine ⟨(1040077465717 / 64) / (2 * (453353 / 16)), by norm_num, ?_⟩
    unfold phiHatX
    norm_num

private lemma E48272239_alphaHom_P5 :
    alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P5 = 0 := by
  rw [alphaHom_eq_zero_iff]
  dsimp only [E48272239_P5, E48272239_Q2, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · rw [alpha_some_ne_zero (by unfold phiHatX; norm_num)]
    refine ⟨(3335904947099820 / 1331) / (2 * (20294584434 / 121)), by norm_num, ?_⟩
    unfold phiHatX
    norm_num

private lemma E48272239_beta_P4 :
    betaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P4 =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (857 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E48272239_P4, E48272239_Q1, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 48272239 (453353 / 16) (1040077465717 / 64) ≠ 48272239 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(453353 / 16 - 2 * 48272239) / (2 * (453353 / 16)) * (23 / 4), by norm_num, ?_⟩
    unfold phiHatX
    norm_num

private lemma E48272239_beta_P5 :
    betaHom (by norm_num : (48272239 : ℚ) ≠ 0) E48272239_P5 =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (1714 : ℚ) (by norm_num))) := by
  change Additive.ofMul (QuotientGroup.mk _) = _
  congr 1
  rw [quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_mk0]
  dsimp only [E48272239_P5, E48272239_Q2, phiHatPoint]
  split_ifs with hX
  · norm_num at hX
  · have hx_ne : phiHatX 48272239 (20294584434 / 121) (3335904947099820 / 1331) ≠ 48272239 := by
      unfold phiHatX; norm_num
    rw [beta_some_ne_n hx_ne]
    refine ⟨(20294584434 / 121 - 2 * 48272239) / (2 * (20294584434 / 121)) * (3441 / 11),
      by norm_num, ?_⟩
    unfold phiHatX
    norm_num

private lemma not_sqEquiv_symm {a b : ℚ} (h : ¬ SqEquiv b a) : ¬ SqEquiv a b := by
  rintro ⟨c, hc, hcab⟩
  exact h ⟨c⁻¹, inv_ne_zero hc, by
    rw [hcab, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, mul_one]⟩

private lemma not_sqEquiv_int_of_prime_dvd_not_dvd {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {p : ℕ} (hp : Nat.Prime p) (hdvd : (p : ℤ) ∣ a) (hndvd2 : ¬ (p : ℤ) ^ 2 ∣ a)
    (hnb : ¬ (p : ℤ) ∣ b) : ¬ SqEquiv (a : ℚ) (b : ℚ) := by
  rintro ⟨c, hc0, hcab⟩
  have : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) hcab
  rw [padicValRat.mul (by exact_mod_cast hb0) (pow_ne_zero 2 hc0), padicValRat.pow] at hv
  obtain ⟨k, hk⟩ := hdvd
  have hpk : ¬ (p : ℤ) ∣ k := fun h => hndvd2 (by rw [hk, pow_two]; exact mul_dvd_mul_left _ h)
  have hk0 : k ≠ 0 := fun h => ha0 (by rw [hk, h, mul_zero])
  have hva : padicValRat p (a : ℚ) = 1 := by
    rw [hk, Int.cast_mul, Int.cast_natCast,
        padicValRat.mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hk0),
        padicValRat_prime_self' hp, padicValRat_int_zero_of_not_dvd' hp hpk, add_zero]
  have hvb : padicValRat p (b : ℚ) = 0 := padicValRat_int_zero_of_not_dvd' hp hnb
  rw [hva, hvb, zero_add] at hv
  omega

private lemma E48272239_sep_by_alpha_int
    {Q : (En (48272239 : ℚ)).toAffine.Point} {a : ℤ} (ha0 : a ≠ 0)
    {p₁ p₂ : ℕ} (hp1 : Nat.Prime p₁) (hp2 : Nat.Prime p₂)
    (h1 : (p₁ : ℤ) ∣ a) (h1n : ¬ (p₁ : ℤ) ^ 2 ∣ a)
    (h2 : ¬ (p₂ : ℤ) ∣ a) (h2d : (p₂ : ℤ) ∣ 48272239) (h2n : ¬ (p₂ : ℤ) ^ 2 ∣ 48272239)
    (hQ : alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) Q =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (a : ℚ) (by exact_mod_cast ha0)))) :
    let hnQ : (48272239 : ℚ) ≠ 0 := by norm_num
    alphaHom hnQ Q ≠ alphaHom hnQ 0 ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 0 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some 48272239 0 (En_nonsingular_of_eq hnQ (by ring))) ∧
    alphaHom hnQ Q ≠ alphaHom hnQ (.some (-48272239) 0 (En_nonsingular_of_eq hnQ (by ring))) := by
  intro hnQ
  have hmk_ne : ∀ {R : (En (48272239 : ℚ)).toAffine.Point} {b : ℤ},
      alpha (48272239 : ℚ) R = (b : ℚ) → ¬ SqEquiv (a : ℚ) (b : ℚ) →
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (a : ℚ) (by exact_mod_cast ha0))) ≠
        alphaHom hnQ R := by
    intro R b hR_eq hnot heq
    change Additive.ofMul (QuotientGroup.mk (Units.mk0 (a : ℚ) (by exact_mod_cast ha0))) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha (48272239 : ℚ) R)
        (alpha_ne_zero (48272239 : ℚ) R))) at heq
    rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv,
        Units.val_mk0, Units.val_mk0, hR_eq] at heq
    exact hnot heq
  have hp1_ndvd_1 : ¬ (p₁ : ℤ) ∣ 1 := fun hd => hp1.not_dvd_one (Int.natCast_dvd.mp hd)
  have hp1_ndvd_neg1 : ¬ (p₁ : ℤ) ∣ (-1) := fun hd => hp1_ndvd_1 (dvd_neg.mp hd)
  have h2d_neg : (p₂ : ℤ) ∣ (-48272239) := dvd_neg.mpr h2d
  have h2n_neg : ¬ (p₂ : ℤ) ^ 2 ∣ (-48272239) := fun hd => h2n (dvd_neg.mp hd)
  rw [hQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hmk_ne (alpha_zero 48272239)
      (not_sqEquiv_int_of_prime_dvd_not_dvd ha0 one_ne_zero hp1 h1 h1n hp1_ndvd_1)
  · exact hmk_ne (by simpa using alpha_some_zero (48272239 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring)))
      (not_sqEquiv_int_of_prime_dvd_not_dvd ha0 (by norm_num) hp1 h1 h1n hp1_ndvd_neg1)
  · exact hmk_ne (alpha_some_ne_zero (by norm_num) (En_nonsingular_of_eq hnQ (by ring)))
      (not_sqEquiv_symm (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) ha0 hp2 h2d h2n h2))
  · exact hmk_ne (alpha_some_ne_zero (by norm_num) (En_nonsingular_of_eq hnQ (by ring)))
      (not_sqEquiv_symm (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) ha0 hp2 h2d_neg h2n_neg h2))

/-- The five points `E48272239_P1..P5` on `E_48272239(ℚ)` are `ℤ`-linearly independent. -/
theorem E48272239_rank_ge_five :
    LinearIndependent ℤ ![E48272239_P1, E48272239_P2, E48272239_P3, E48272239_P4, E48272239_P5] := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp23 : Nat.Prime 23 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp79 : Nat.Prime 79 := by norm_num
  have hp857 : Nat.Prime 857 := by norm_num
  have hn : (0 : ℤ) < 48272239 := by norm_num
  refine linearIndependent_of_deltaHom_descent hn
    ![E48272239_P1, E48272239_P2, E48272239_P3, E48272239_P4, E48272239_P5] ?_
  intro e he he0
  dsimp only
  let hnQ : (48272239 : ℚ) ≠ 0 := by norm_num
  let T0 : (En (48272239 : ℚ)).toAffine.Point := .some 0 0 (En_nonsingular_of_eq hnQ (by ring))
  let T1 : (En (48272239 : ℚ)).toAffine.Point := .some 48272239 0 (En_nonsingular_of_eq hnQ (by ring))
  let T2 : (En (48272239 : ℚ)).toAffine.Point := .some (-48272239) 0 (En_nonsingular_of_eq hnQ (by ring))
  have hb_0 : beta (48272239 : ℚ) 0 = 1 := beta_zero 48272239
  have hb_T0 : beta (48272239 : ℚ) T0 = -48272239 := by
    simpa [T0] using beta_some_ne_n (n := (48272239 : ℚ)) (x := 0) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
  have hb_T1 : beta (48272239 : ℚ) T1 = 2 := by
    simpa [T1] using beta_some_eq_n (48272239 : ℚ) 0 (En_nonsingular_of_eq hnQ (by ring))
  have hb_T2 : beta (48272239 : ℚ) T2 = -96544478 := by
    have h := beta_some_ne_n (n := (48272239 : ℚ)) (x := -48272239) (y := 0)
      (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
    norm_num at h
    simpa [T2] using h
  have halpha_sep : ∀ Q : (En (48272239 : ℚ)).toAffine.Point,
      alphaHom hnQ Q ≠ alphaHom hnQ 0 ∧ alphaHom hnQ Q ≠ alphaHom hnQ T0 ∧
      alphaHom hnQ Q ≠ alphaHom hnQ T1 ∧ alphaHom hnQ Q ≠ alphaHom hnQ T2 →
      deltaHom hnQ Q ≠ 0 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T0 ∧
      deltaHom hnQ Q ≠ deltaHom hnQ T1 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T2 := by
    intro Q ⟨h0, h1, h2, h3⟩
    rw [map_zero] at h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hd; exact h0 (congrArg Prod.fst hd)
    · intro hd; exact h1 (congrArg Prod.fst hd)
    · intro hd; exact h2 (congrArg Prod.fst hd)
    · intro hd; exact h3 (congrArg Prod.fst hd)
  have hbeta_sep : ∀ Q : (En (48272239 : ℚ)).toAffine.Point,
      ∀ {a : ℤ} (ha0 : a ≠ 0),
      betaHom hnQ Q = Additive.ofMul (QuotientGroup.mk (Units.mk0 (a : ℚ) (by exact_mod_cast ha0))) →
      ¬ SqEquiv (a : ℚ) 1 → ¬ SqEquiv (a : ℚ) (-48272239) →
      ¬ SqEquiv (a : ℚ) 2 → ¬ SqEquiv (a : ℚ) (-96544478) →
      deltaHom hnQ Q ≠ 0 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T0 ∧
      deltaHom hnQ Q ≠ deltaHom hnQ T1 ∧ deltaHom hnQ Q ≠ deltaHom hnQ T2 := by
    intro Q a ha0 hQa hn0 hn1 hn2 hn3
    have hbne : ∀ {R : (En (48272239 : ℚ)).toAffine.Point} {b : ℚ},
        beta 48272239 R = b → ¬ SqEquiv (a : ℚ) b → betaHom hnQ Q ≠ betaHom hnQ R := by
      intro R b hR hnot heq
      rw [hQa] at heq
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 (a : ℚ) (by exact_mod_cast ha0))) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta 48272239 R)
          (beta_ne_zero 48272239 R))) at heq
      rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv,
          Units.val_mk0, Units.val_mk0, hR] at heq
      exact hnot heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hd
      have h0' : betaHom hnQ Q = betaHom hnQ 0 := by
        have h1 : betaHom hnQ Q = 0 := congrArg Prod.snd hd
        simpa [map_zero] using h1
      exact hbne hb_0 hn0 h0'
    · intro hd; exact hbne hb_T0 hn1 (congrArg Prod.snd hd)
    · intro hd; exact hbne hb_T1 hn2 (congrArg Prod.snd hd)
    · intro hd; exact hbne hb_T2 hn3 (congrArg Prod.snd hd)
  have hsum : (∑ i : Fin 5, e i • (![E48272239_P1, E48272239_P2, E48272239_P3,
        E48272239_P4, E48272239_P5] : Fin 5 → _) i) =
      e 0 • E48272239_P1 + e 1 • E48272239_P2 + e 2 • E48272239_P3 +
      e 3 • E48272239_P4 + e 4 • E48272239_P5 := by
    simp [Fin.sum_univ_five, add_assoc]
  rw [hsum]
  rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;>
    rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3 <;> rcases he 4 with h4 | h4
  · exfalso; apply he0; ext i; fin_cases i <;> assumption
  · -- (0,0,0,0,1): beta = 1714 = 2 * 857
    exact hbeta_sep _ (a := 1714) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_beta_P5])
      (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp2 (by norm_num) (by norm_num) (by norm_num))
      (not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)))
      (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp857 (by norm_num) (by norm_num) (by norm_num))
      (not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)))
  · -- (0,0,0,1,0): beta = 857
    exact hbeta_sep _ (a := 857) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_beta_P4])
      (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp857 (by norm_num) (by norm_num) (by norm_num))
      (not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)))
      (not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp857 (by norm_num) (by norm_num) (by norm_num))
      (not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)))
  · -- (0,0,0,1,1): alphaHom = 0 (separates T1), betaHom = [2] (separates 0, T0, T2)
    have hb45 : betaHom hnQ (E48272239_P4 + E48272239_P5) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 (2 : ℚ) (by norm_num))) := by
      rw [map_add, E48272239_beta_P4, E48272239_beta_P5, ← ofMul_mul,
          ← QuotientGroup.mk_mul]
      congr 1
      rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
      exact ⟨857, by norm_num, by norm_num⟩
    have ha45 : alphaHom hnQ (E48272239_P4 + E48272239_P5) = 0 := by
      rw [map_add, E48272239_alphaHom_P4, E48272239_alphaHom_P5, add_zero]
    rw [h0, h1, h2, h3, h4]
    simp only [zero_zsmul, one_zsmul, zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hd
      have h0' : betaHom hnQ (E48272239_P4 + E48272239_P5) = 0 := congrArg Prod.snd hd
      rw [hb45, show (0 : Additive SqClass) = Additive.ofMul (QuotientGroup.mk (1 : ℚˣ)) from rfl,
          Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv, Units.val_mk0, Units.val_one] at h0'
      exact not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp2
        (by norm_num) (by norm_num) (by norm_num) h0'
    · intro hd
      have h0' : betaHom hnQ (E48272239_P4 + E48272239_P5) = betaHom hnQ T0 := congrArg Prod.snd hd
      rw [hb45] at h0'
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 (2 : ℚ) (by norm_num))) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta 48272239 T0) (beta_ne_zero 48272239 T0))) at h0'
      rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv,
          Units.val_mk0, Units.val_mk0, hb_T0] at h0'
      exact not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)) h0'
    · intro hd
      have h0' : alphaHom hnQ (E48272239_P4 + E48272239_P5) = alphaHom hnQ T1 := congrArg Prod.fst hd
      rw [ha45, eq_comm, alphaHom_eq_zero_iff] at h0'
      have hT1 : alpha 48272239 T1 = 48272239 := by
        simpa [T1] using alpha_some_ne_zero (n := (48272239 : ℚ)) (x := 48272239) (y := 0)
          (by norm_num) (En_nonsingular_of_eq hnQ (by ring))
      rw [hT1] at h0'
      exact not_sqEquiv_int_of_prime_dvd_not_dvd (by norm_num) (by norm_num) hp23
        (by norm_num) (by norm_num) (by norm_num) h0'
    · intro hd
      have h0' : betaHom hnQ (E48272239_P4 + E48272239_P5) = betaHom hnQ T2 := congrArg Prod.snd hd
      rw [hb45] at h0'
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 (2 : ℚ) (by norm_num))) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 (beta 48272239 T2) (beta_ne_zero 48272239 T2))) at h0'
      rw [Additive.ofMul.injective.eq_iff, quotient_mk_eq_iff_sqEquiv,
          Units.val_mk0, Units.val_mk0, hb_T2] at h0'
      exact not_sqEquiv_symm (not_sqEquiv_of_neg_pos (by norm_num) (by norm_num)) h0'
  -- Remaining 28 cases all have (e0, e1, e2) ≠ (0, 0, 0).
  -- Case (0,0,1,*,*): alpha = -2449
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -2449) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P3, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -2449) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P3, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -2449) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P3, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -2449) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P3, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  -- Case (0,1,0,*,*): alpha = -67703
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -67703) (by norm_num) hp79 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P2, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -67703) (by norm_num) hp79 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P2, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -67703) (by norm_num) hp79 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P2, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -67703) (by norm_num) hp79 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P2, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  -- Case (0,1,1,*,*): alpha = (-67703) * (-2449) = 26567 * 79^2
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 26567) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P2, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨79, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 26567) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P2, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨79, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 26567) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P2, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨79, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 26567) (by norm_num) hp31 hp23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P2, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨79, by norm_num, by norm_num⟩))
  -- Case (1,0,0,*,*): alpha = 611041
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 611041) (by norm_num) hp23 hp79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P1, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 611041) (by norm_num) hp23 hp79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P1, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 611041) (by norm_num) hp23 hp79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P1, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 611041) (by norm_num) hp23 hp79
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]; simp [E48272239_alphaHom_P1, E48272239_alphaHom_P4, E48272239_alphaHom_P5]))
  -- Case (1,0,1,*,*): alpha = 611041 * (-2449) = -1557169 * 31^2
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -1557169) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨31, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -1557169) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨31, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -1557169) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨31, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -1557169) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P3, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨31, by norm_num, by norm_num⟩))
  -- Case (1,1,0,*,*): alpha = 611041 * (-67703) = -56327 * 857^2
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -56327) (by norm_num) hp23 hp857
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨857, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -56327) (by norm_num) hp23 hp857
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨857, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -56327) (by norm_num) hp23 hp857
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨857, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := -56327) (by norm_num) hp23 hp857
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P4,
            E48272239_alphaHom_P5, ← ofMul_mul, ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨857, by norm_num, by norm_num⟩))
  -- Case (1,1,1,*,*): alpha = 611041 * (-67703) * (-2449) = 23 * (31*79*857)^2
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 23) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P3,
            E48272239_alphaHom_P4, E48272239_alphaHom_P5, ← ofMul_mul,
            ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨2098793, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 23) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P3,
            E48272239_alphaHom_P4, E48272239_alphaHom_P5, ← ofMul_mul,
            ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨2098793, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 23) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P3,
            E48272239_alphaHom_P4, E48272239_alphaHom_P5, ← ofMul_mul,
            ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨2098793, by norm_num, by norm_num⟩))
  · exact halpha_sep _ (E48272239_sep_by_alpha_int (a := 23) (by norm_num) hp23 hp31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [h0, h1, h2, h3, h4]
          simp only [map_add, zero_zsmul, one_zsmul, zero_add, add_zero,
            E48272239_alphaHom_P1, E48272239_alphaHom_P2, E48272239_alphaHom_P3,
            E48272239_alphaHom_P4, E48272239_alphaHom_P5, ← ofMul_mul,
            ← QuotientGroup.mk_mul]
          congr 1; rw [quotient_mk_eq_iff_sqEquiv, Units.val_mul, Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0]
          exact ⟨2098793, by norm_num, by norm_num⟩))

theorem mwRank_48272239_ge_five : 5 ≤ mwRank 48272239 :=
  mwRank_ge_of_linearIndependent (n := 48272239) (by norm_num)
    ![E48272239_P1, E48272239_P2, E48272239_P3, E48272239_P4, E48272239_P5]
    E48272239_rank_ge_five

theorem isCongruentNumber_48272239 : IsCongruentNumber 48272239 := by
  rw [congruent_iff_exists_non_two_torsion 48272239 (by norm_num)]
  refine ⟨E48272239_P1, ?_⟩
  intro h2
  have hdep : ¬ LinearIndependent ℤ
      ![E48272239_P1, E48272239_P2, E48272239_P3, E48272239_P4, E48272239_P5] := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 5,
        (if i = 0 then (2 : ℤ) else 0) •
          ![E48272239_P1, E48272239_P2, E48272239_P3, E48272239_P4, E48272239_P5] i = 0 := by
      simp [Fin.sum_univ_five, two_zsmul, h2]
    have h0 := hli _ hsum 0
    norm_num at h0
  exact hdep E48272239_rank_ge_five

private lemma alphaHom_48272239_mem_Q_S_2 (P : (En (48272239 : ℚ)).toAffine.Point) :
    (alphaHom (by norm_num : (48272239 : ℚ) ≠ 0) P).toMul ∈
      Q_S_2 ({23, 31, 79, 857} : Finset ℕ) := by
  intro q hq hqS
  change padicParity q (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hq]
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (48272239 : ℚ)).toAffine.Point) = 0 from rfl,
        Units.val_mk0, alpha_zero]; simp
  · by_cases hx : x = 0
    · subst hx; rw [Units.val_mk0, alpha_some_zero]; simp
    · rw [Units.val_mk0, alpha_some_ne_zero hx]
      have hq_ndvd : ¬ (q : ℤ) ∣ (48272239 : ℤ) := by
        intro hd
        apply hqS
        have hdN : q ∣ 23 * 31 * 79 * 857 := by
          have : (48272239 : ℕ) = 23 * 31 * 79 * 857 := by norm_num
          rw [← this]
          exact Int.natCast_dvd.mp hd
        have hp23 : Nat.Prime 23 := by norm_num
        have hp31 : Nat.Prime 31 := by norm_num
        have hp79 : Nat.Prime 79 := by norm_num
        have hp857 : Nat.Prime 857 := by norm_num
        rcases hq.dvd_mul.mp hdN with h23_79 | h857
        · rcases hq.dvd_mul.mp h23_79 with h23_31 | h79
          · rcases hq.dvd_mul.mp h23_31 with h23 | h31
            · rw [(Nat.prime_dvd_prime_iff_eq hq hp23).mp h23]; simp
            · rw [(Nat.prime_dvd_prime_iff_eq hq hp31).mp h31]; simp
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp79).mp h79]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp857).mp h857]; simp
      exact even_padicValRat_of_En_not_dvd (by norm_num) hq hq_ndvd hx
        ((En_equation_iff 48272239 x y).mp hns.1)

private lemma alphaDualHom_48272239_mem_Q_S_2 (Q : (EnDual (48272239 : ℚ)).toAffine.Point) :
    (alphaDualHom (by norm_num : (48272239 : ℚ) ≠ 0) Q).toMul ∈
      Q_S_2 ({2, 857} : Finset ℕ) := by
  have hp23 : Nat.Prime 23 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp79 : Nat.Prime 79 := by norm_num
  have hp857 : Nat.Prime 857 := by norm_num
  let S : Finset ℕ := {2, 23, 31, 79, 857}
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      [exact Nat.prime_two; exact hp23; exact hp31; exact hp79; exact hp857]
  have hsupp : ∀ Q' : (EnDual (48272239 : ℚ)).toAffine.Point, ∀ r : ℕ, r.Prime → r ∉ S →
      Even (padicValRat r (alphaDual 48272239 Q')) := by
    intro Q' r hr hrS
    have hmem := alphaDualHom_mem_Q_S_2 (n := 48272239) (by norm_num) Q'
    have hr_sup : r ∉ supportPrimes 48272239 := by
      intro hs
      apply hrS
      rw [supportPrimes, Nat.mem_primeFactors] at hs
      have hdvd : r ∣ 2 * 23 * 31 * 79 * 857 := by
        simpa [show Int.natAbs (2 * 48272239) = 2 * 23 * 31 * 79 * 857 by norm_num] using hs.2.1
      rcases hr.dvd_mul.mp hdvd with h_pre | h857
      · rcases hr.dvd_mul.mp h_pre with h_pre2 | h79
        · rcases hr.dvd_mul.mp h_pre2 with h_pre3 | h31
          · rcases hr.dvd_mul.mp h_pre3 with h2 | h23
            · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2]; simp [S]
            · rw [(Nat.prime_dvd_prime_iff_eq hr hp23).mp h23]; simp [S]
          · rw [(Nat.prime_dvd_prime_iff_eq hr hp31).mp h31]; simp [S]
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp79).mp h79]; simp [S]
      · rw [(Nat.prime_dvd_prime_iff_eq hr hp857).mp h857]; simp [S]
    have hpar := hmem r hr hr_sup
    change padicParity r (QuotientGroup.mk _) = 1 at hpar
    rwa [padicParity_mk_eq_one_iff hr, Units.val_mk0] at hpar
  obtain ⟨r, hr0, ha_eq⟩ := dual_sqClass_oddSupport_equation (n := 48272239) (by norm_num) S hS hsupp Q
  let d : ℕ := oddSupportProd S (alphaDual 48272239 Q)
  have hd_pos : 0 < d := oddSupportProd_pos hS _
  have hd_dvd : d ∣ 2 * 23 * 31 * 79 * 857 := by
    have h1 := oddSupportProd_dvd_prod S (alphaDual 48272239 Q)
    have hprod : ∏ x ∈ S, x = 2 * 23 * 31 * 79 * 857 := by decide
    rwa [hprod] at h1
  have hno_sq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ 2 * 23 * 31 * 79 * 857 := by
    intro q hq hq2
    have hqd : q ∣ 2 * 23 * 31 * 79 * 857 :=
      dvd_trans (by rw [pow_two]; exact dvd_mul_right q q) hq2
    rcases hq.dvd_mul.mp hqd with hpre | h857
    · rcases hq.dvd_mul.mp hpre with hpre2 | h79
      · rcases hq.dvd_mul.mp hpre2 with hpre3 | h31
        · rcases hq.dvd_mul.mp hpre3 with h2 | h23
          · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2] at hq2; norm_num at hq2
          · rw [(Nat.prime_dvd_prime_iff_eq hq hp23).mp h23] at hq2; norm_num at hq2
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp31).mp h31] at hq2; norm_num at hq2
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp79).mp h79] at hq2; norm_num at hq2
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp857).mp h857] at hq2; norm_num at hq2
  have hno_23_31_79 : ¬ 23 ∣ d ∧ ¬ 31 ∣ d ∧ ¬ 79 ∣ d := by
    have hnot_one : ∀ q : ℕ, q.Prime → q ∣ d → 1 = (d : ℚ) * r ^ 2 → False := by
      intro q hq hqd h1
      have : Fact q.Prime := ⟨hq⟩
      have hlt := congrArg (padicValRat q) h1
      obtain ⟨m, hm_eq⟩ := id hqd
      have hqm : ¬ (q : ℤ) ∣ (m : ℤ) := by
        intro hmZ
        have hmN : q ∣ m := Int.natCast_dvd.mp hmZ
        have hq2 : q ^ 2 ∣ 2 * 23 * 31 * 79 * 857 :=
          dvd_trans (by rw [hm_eq, pow_two]; exact mul_dvd_mul_left q hmN) hd_dvd
        exact hno_sq q hq hq2
      have hm_pos : 0 < m := by
        by_contra hm0; have hm0' : m = 0 := by omega
        rw [hm0', mul_zero] at hm_eq; omega
      have hmQ0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [show (d : ℚ) * r ^ 2 = (q : ℚ) * ((m : ℚ) * r ^ 2) by rw [hm_eq, Nat.cast_mul]; ring,
          padicValRat.mul (by exact_mod_cast hq.ne_zero) (mul_ne_zero hmQ0 (pow_ne_zero 2 hr0)),
          padicValRat.mul hmQ0 (pow_ne_zero 2 hr0),
          padicValRat_prime_self' hq,
          show padicValRat q (m : ℚ) = 0 from by
            simpa using padicValRat_int_zero_of_not_dvd' hq hqm,
          padicValRat.pow, padicValRat.one] at hlt
      push_cast at hlt
      omega
    have hkill : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ 48272239 → ¬ q ^ 2 ∣ 48272239 → ¬ q ∣ d := by
      intro q hq hq4 hqn hq2n hqd
      rcases Q with _ | ⟨X, Y, hns⟩
      · rw [show (Affine.Point.zero : (EnDual (48272239 : ℚ)).toAffine.Point) = 0 from rfl,
            alphaDual_zero] at ha_eq
        exact hnot_one q hq hqd ha_eq
      · by_cases hX : X = 0
        · subst hX; rw [alphaDual_some_zero] at ha_eq; exact hnot_one q hq hqd ha_eq
        · have ha_eq' : X = (d : ℚ) * r ^ 2 := by
            simpa only [d, alphaDual_some_ne_zero hX] using ha_eq
          have hcurve := (EnDual_equation_iff 48272239 X Y).mp hns.1
          obtain ⟨cN, hcN⟩ := dvd_trans hd_dvd (show 2 * 23 * 31 * 79 * 857 ∣ 4 * 48272239 ^ 2 by
            norm_num)
          have hdc : (d : ℤ) * (cN : ℤ) = 4 * (48272239 : ℤ) ^ 2 := by exact_mod_cast hcN.symm
          obtain ⟨W, U, V, hcop, heq⟩ :=
            dual_sqClass_int_equation' (n := 48272239) (d := d) (c := cN)
              (by exact_mod_cast hd_pos.ne') hdc
              (oddSupportProd_int_dvd_of_dvd_sq S hS _)
              hX hcurve hr0 ha_eq'
          have hqdZ : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hqd
          have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
          obtain ⟨d₀, hd₀⟩ := hqd
          have hq_ndvd_d0 : ¬ q ∣ d₀ := by
            intro hq_d0
            have hq2 : q ^ 2 ∣ 2 * 23 * 31 * 79 * 857 :=
              dvd_trans (by rw [hd₀, pow_two]; exact mul_dvd_mul_left q hq_d0) hd_dvd
            exact hno_sq q hq hq2
          have hqcZ : (q : ℤ) ∣ (cN : ℤ) := by
            have hdiv : (q : ℤ) ∣ (d₀ : ℤ) * (cN : ℤ) := by
              obtain ⟨m, hm⟩ := hqn
              have hdiv_d : (d : ℤ) * (cN : ℤ) = (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := by
                rw [hdc, show (48272239 : ℤ) = (q : ℤ) * (m : ℤ) by exact_mod_cast hm]; ring
              have hq0Z : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
              have hmul : (q : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) =
                  (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := by
                calc (q : ℤ) * ((d₀ : ℤ) * (cN : ℤ)) = (d : ℤ) * (cN : ℤ) := by
                      rw [hd₀, Nat.cast_mul]; ring
                  _ = (q : ℤ) * ((q : ℤ) * (4 * (m : ℤ) ^ 2)) := hdiv_d
              exact ⟨4 * (m : ℤ) ^ 2, mul_left_cancel₀ hq0Z hmul⟩
            exact (hqZ.dvd_or_dvd hdiv).resolve_left (fun hdZ => hq_ndvd_d0 (Int.natCast_dvd.mp hdZ))
          exact no_primitive_sol_dual_of_prime_mod_four_eq_three hq hq4
            (by exact_mod_cast hqn) (fun (hsq : (q : ℤ) ^ 2 ∣ (48272239 : ℤ)) =>
              hq2n (Int.natCast_dvd.mp hsq))
            hqdZ hqcZ hdc hcop heq
    exact ⟨hkill 23 hp23 (by norm_num) (by norm_num) (by norm_num),
           hkill 31 hp31 (by norm_num) (by norm_num) (by norm_num),
           hkill 79 hp79 (by norm_num) (by norm_num) (by norm_num)⟩
  intro q hq hq2_857
  change padicParity q (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hq, Units.val_mk0]
  by_cases hqS : q ∈ S
  · have hq_ne : q = 23 ∨ q = 31 ∨ q = 79 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hqS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq2_857
      rcases hqS with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hq2_857.1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hq2_857.2
    have hq_ndvd : ¬ q ∣ d := by
      rcases hq_ne with rfl | rfl | rfl
      · exact hno_23_31_79.1
      · exact hno_23_31_79.2.1
      · exact hno_23_31_79.2.2
    have : Fact q.Prime := ⟨hq⟩
    have h_eq' : alphaDual 48272239 Q = (d : ℚ) * r ^ 2 := ha_eq
    rw [h_eq', padicValRat.mul (by exact_mod_cast hd_pos.ne') (pow_ne_zero 2 hr0),
        padicValRat.pow]
    have hvd : padicValRat q (d : ℚ) = 0 := by
      simpa using padicValRat_int_zero_of_not_dvd' hq
        (fun (hdZ : (q : ℤ) ∣ (d : ℤ)) => hq_ndvd (Int.natCast_dvd.mp hdZ))
    rw [hvd, zero_add]
    push_cast
    exact ⟨padicValRat q r, two_mul _⟩
  · exact hsupp Q q hq hqS

/-- Exact Mordell–Weil rank of `E_48272239`: `mwRank 48272239 = 5`. -/
theorem mwRank_48272239_eq_five : mwRank 48272239 = 5 := by
  have h1 : Nat.card (Set.range (alphaHom (by norm_num : (48272239 : ℚ) ≠ 0))) ≤ 32 := by
    have hle := card_range_alphaHom_le (n := 48272239) (by norm_num)
      {23, 31, 79, 857} alphaHom_48272239_mem_Q_S_2
    have hcard : ({23, 31, 79, 857} : Finset ℕ).card = 4 := by decide
    simpa [hcard] using hle
  have h2 : Nat.card (Set.range (alphaDualHom (by norm_num : (48272239 : ℚ) ≠ 0))) ≤ 4 := by
    have hle := card_range_alphaDualHom_pos_le (n := 48272239) (by norm_num)
      {2, 857} alphaDualHom_48272239_mem_Q_S_2
    have hcard : ({2, 857} : Finset ℕ).card = 2 := by decide
    simpa [hcard] using hle
  have hbound : 4 * 2 ^ mwRank 48272239 ≤ 128 := by
    calc 4 * 2 ^ mwRank 48272239
        ≤ Nat.card (Set.range (alphaHom (by norm_num : (48272239 : ℚ) ≠ 0))) *
          Nat.card (Set.range (alphaDualHom (by norm_num : (48272239 : ℚ) ≠ 0))) :=
          two_pow_mwRank_mul_four_le 48272239 (by norm_num)
      _ ≤ 32 * 4 := Nat.mul_le_mul h1 h2
      _ = 128 := by norm_num
  have hpow : 2 ^ mwRank 48272239 ≤ 32 := by omega
  have hle5 : mwRank 48272239 ≤ 5 := by
    by_contra hgt
    have hge6 : 6 ≤ mwRank 48272239 := by omega
    have h64 : 64 ≤ 2 ^ mwRank 48272239 :=
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ mwRank 48272239 := Nat.pow_le_pow_right (by norm_num) hge6
    omega
  exact le_antisymm hle5 mwRank_48272239_ge_five

theorem twoIsogenyShaBound_48272239_eq_one :
    twoIsogenyShaBound 48272239 32 4 = 1 :=
  twoIsogenyShaBound_eq_one_of_lt
    (by rw [mwRank_48272239_eq_five]; norm_num)
    (by rw [mwRank_48272239_eq_five]; norm_num)

end ExactRankFiveCurve

end Bsd389a1
