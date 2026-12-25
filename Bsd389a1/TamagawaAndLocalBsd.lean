import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Bsd389a1.ExactRankZeroFamily
import Bsd389a1.ExactRankOneCurves
import Bsd389a1.ExactRankTwoE34
import Bsd389a1.ExactRankTwoMoreCurves
import Bsd389a1.ExactRankThreeE1254
import Bsd389a1.ExactRankFourCurve

/-!
# Exact Torsion Order, Local Tamagawa Numbers, and BSD Leading-Coefficient Formula

Proves:
1. **Exact torsion order (`card_torsion_En`)**:
   for every `n : ℕ` with `n ≠ 0`, `Nat.card (AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point)) = 4`,
   i.e., `E_n(ℚ)_tors = E_n(ℚ)[2] = {0, (0, 0), (n, 0), (-n, 0)}`.
2. **Local Tamagawa numbers and product (`tamagawaOddPrime`, `tamagawaProduct`)**:
   `tamagawaProduct n c2 = c2 * 4 ^ ((n.primeFactors.erase 2).card)` and positivity `0 < tamagawaProduct n c2`.
3. **Formal BSD Leading-Coefficient Formula (`SatisfiesBsdLeadingFormula`)**:
   - `bsd_torsion_sq_eq_sixteen`
   - `bsd_leading_pos_of_formula`
   - Specializations to `E_34`, `E_41`, `E_65`, `E_1254`, and `E_29274`.
-/

namespace Bsd389a1

open WeierstrassCurve

section ExactTorsionOrder

private lemma legendreSym_congr_zmod {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

private lemma card_EnZMod_eq_add_one {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {n : ℤ} (hpn : ¬ (p : ℤ) ∣ n) :
    Nat.card ((EnZMod (n : ZMod p)).toAffine.Point) = p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2Z : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hnZ : (n : ZMod p) ≠ 0 := by
    intro h0
    exact hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
  let PType := Σ x : ZMod p, { y : ZMod p // y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x }
  let e : (EnZMod (n : ZMod p)).toAffine.Point ≃ Unit ⊕ PType :=
    { toFun := fun P => match P with
        | .zero => Sum.inl ()
        | .some x y hns => Sum.inr ⟨x, ⟨y, (EnZMod_equation_iff _ x y).mp hns.1⟩⟩
      invFun := fun s => match s with
        | Sum.inl () => 0
        | Sum.inr ⟨x, ⟨y, heq⟩⟩ => .some x y (EnZMod_nonsingular_of_eq h2Z hnZ heq)
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | ⟨x, ⟨y, heq⟩⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_sigma]
  have hsumZ : ((∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x } : ℕ) : ℤ) =
      (p : ℤ) := by
    push_cast
    have hterm : ∀ x : ZMod p,
        (Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x } : ℤ) =
          legendreSym p ((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ)) + 1 := by
      intro x
      have hcard := legendreSym.card_sqrts p hp2 ((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ))
      have hset : Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x } =
          { y : ZMod p | y ^ 2 = (((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ) : ℤ) : ZMod p) }.toFinset.card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨y, hy⟩ => ⟨y, by
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
              push_cast
              simpa [ZMod.natCast_zmod_val] using hy⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, by
              simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
              push_cast at hy
              simpa [ZMod.natCast_zmod_val] using hy⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [hset, hcard]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
    have hsum_leg : ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ)) = 0 := by
      have hneg_sum :
          ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ)) =
          ∑ x : ZMod p, legendreSym p ((((-x).val : ℤ) ^ 3 - n ^ 2 * ((-x).val : ℤ))) :=
        (Equiv.sum_comp (Equiv.neg (ZMod p)) _).symm
      have hneg_term : ∀ x : ZMod p,
          legendreSym p ((((-x).val : ℤ) ^ 3 - n ^ 2 * ((-x).val : ℤ))) =
            -legendreSym p ((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ)) := by
        intro x
        have hcongr : ((((-x).val : ℤ) ^ 3 - n ^ 2 * ((-x).val : ℤ) : ℤ) : ZMod p) =
            (((-((x.val : ℤ) ^ 3 - n ^ 2 * (x.val : ℤ)) : ℤ) : ZMod p)) := by
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        have hneg1 : legendreSym p (-1) = -1 := by
          rw [legendreSym.eq_neg_one_iff]
          intro hsq
          have h1 : IsSquare (-1 : ZMod p) := by simpa using hsq
          rw [ZMod.exists_sq_eq_neg_one_iff] at h1
          exact h1 hp4
        rw [legendreSym_congr_zmod hcongr, neg_eq_neg_one_mul, legendreSym.mul, hneg1, neg_one_mul]
      simp_rw [hneg_term, Finset.sum_neg_distrib] at hneg_sum
      linarith
    rw [hsum_leg, zero_add]
  have hsumN : ∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 - (n : ZMod p) ^ 2 * x } = p := by
    exact_mod_cast hsumZ
  rw [hsumN, add_comm]

private lemma En_no_odd_prime_torsion {n : ℤ} (hn : n ≠ 0)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (Q : (En (n : ℚ)).toAffine.Point)
    (hqQ : q • Q = 0) : Q = 0 := by
  by_contra hQ0
  have hcop4q : Nat.Coprime 4 q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2q =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm).pow_left 2
  let a : ℕ := (Nat.chineseRemainder hcop4q 3 1).1
  have ha4 : a ≡ 3 [MOD 4] := (Nat.chineseRemainder hcop4q 3 1).2.1
  have haq : a ≡ 1 [MOD q] := (Nat.chineseRemainder hcop4q 3 1).2.2
  have ha_cop : a.Coprime (4 * q) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · have ha_mod4 : a % 4 = 3 := ha4
      have : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact (this.pow_left 2).symm
    · have ha_modq : a % q = 1 := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using haq
      exact (hq.coprime_iff_not_dvd.mpr fun hqa => by
        have : q ∣ a % q := (Nat.dvd_mod_iff (dvd_refl q)).mpr hqa
        rw [ha_modq] at this
        exact hq.not_dvd_one this).symm
  obtain ⟨ℓ, hℓ_gt, hℓ_prime, hℓ_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * n.natAbs) (mul_ne_zero (by norm_num) hq.ne_zero) ha_cop
  have hℓ4 : ℓ % 4 = 3 := by
    have h1 : ℓ ≡ a [MOD 4] := hℓ_mod.of_dvd (dvd_mul_right 4 q)
    exact (h1.trans ha4).symm ▸ rfl
  have hℓq : ℓ % q = 1 := by
    have h1 : ℓ ≡ a [MOD q] := hℓ_mod.of_dvd (dvd_mul_left q 4)
    have h2 : ℓ ≡ 1 [MOD q] := h1.trans haq
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using h2
  have hℓ2 : ℓ ≠ 2 := by omega
  have hℓ_ndvd : ¬ (ℓ : ℤ) ∣ 2 * n := by
    intro hd
    have hN : ℓ ∣ 2 * n.natAbs := by
      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd
    have hle : ℓ ≤ 2 * n.natAbs := Nat.le_of_dvd (by
      exact mul_pos two_pos (Int.natAbs_pos.mpr hn)) hN
    omega
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hInt : ∀ R : (En (n : ℚ)).toAffine.Point, q • R = 0 →
      R = 0 ∨ ∃ x y h, R = .some x y h ∧ x.den = 1 ∧ y.den = 1 := by
    intro R hqR
    rcases R with _ | ⟨x, y, h⟩
    · left; rfl
    · right
      obtain ⟨hx, hy⟩ := isInt_of_odd_prime_order hn hq hq2
        (WeierstrassCurve.Affine.Point.some_ne_zero _) hqR rfl
      exact ⟨x, y, h, rfl, hx, hy⟩
  have hInt_all : ∀ k : ℤ, ∀ R : (En (n : ℚ)).toAffine.Point, R = k • Q →
      R = 0 ∨ ∃ x y h, R = .some x y h ∧ x.den = 1 ∧ y.den = 1 := by
    intro k R hkR
    refine hInt R ?_
    rw [hkR]
    calc q • (k • Q) = (q : ℤ) • (k • Q) := (natCast_zsmul _ q).symm
      _ = ((q : ℤ) * k) • Q := (mul_zsmul Q (q : ℤ) k).symm
      _ = k • ((q : ℤ) • Q) := by rw [mul_comm, mul_zsmul]
      _ = 0 := by rw [natCast_zsmul, hqQ, zsmul_zero]
  have hred_mul : ∀ m : ℕ, redMod hℓ2 hℓ_ndvd (m • Q) = m • redMod hℓ2 hℓ_ndvd Q := by
    intro m
    induction m with
    | zero => simp [redMod]
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul, ← ih]
      refine redMod_add_of_integral hℓ2 hℓ_ndvd
        (hInt_all m _ (natCast_zsmul Q m).symm)
        (hInt_all 1 _ (one_zsmul Q).symm)
        (hInt_all (m + 1 : ℤ) _ (by rw [add_zsmul, one_zsmul, natCast_zsmul]))
        (hInt_all (m - 1 : ℤ) _ (by rw [sub_zsmul, one_zsmul, natCast_zsmul, sub_eq_add_neg]))
        (hInt_all (2 * m : ℤ) _ (by rw [mul_zsmul, two_zsmul, natCast_zsmul]))
        (hInt_all 2 _ (by rw [two_zsmul]))
  have hqR : q • redMod hℓ2 hℓ_ndvd Q = 0 := by rw [← hred_mul q, hqQ]; rfl
  have hR_ne0 : redMod hℓ2 hℓ_ndvd Q ≠ 0 := by
    rcases hInt Q hqQ with h0 | ⟨x, y, h, rfl, hx, hy⟩
    · exact absurd h0 hQ0
    · simp only [redMod, hx, hy, ↓reduceDIte]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hord : addOrderOf (redMod hℓ2 hℓ_ndvd Q) = q := by
    have hdvd_q : addOrderOf (redMod hℓ2 hℓ_ndvd Q) ∣ q :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqR
    rcases (Nat.dvd_prime hq).mp hdvd_q with h1 | hq'
    · exact absurd (by rw [← one_nsmul (redMod hℓ2 hℓ_ndvd Q), ← h1,
        addOrderOf_nsmul_eq_zero]) hR_ne0
    · exact hq'
  have hdvd_card : q ∣ Nat.card ((EnZMod (n : ZMod ℓ)).toAffine.Point) := by
    rw [← hord]
    exact addOrderOf_dvd_natCard _
  have hℓ_ndvd_n : ¬ (ℓ : ℤ) ∣ n := fun hd => hℓ_ndvd (dvd_mul_of_dvd_right hd 2)
  rw [card_EnZMod_eq_add_one hℓ_prime hℓ4 hℓ_ndvd_n] at hdvd_card
  have hmod_q : (ℓ + 1) % q = 2 % q := by
    rw [Nat.add_mod, hℓq, Nat.mod_eq_of_lt hq.one_lt]
  have hq_dvd_2 : q ∣ 2 := by
    have : (ℓ + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd_card
    rw [this] at hmod_q
    exact Nat.dvd_of_mod_eq_zero hmod_q.symm
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2)

/-- Every torsion point of `E_n(ℚ)` (`n > 0`) is `2`-torsion. -/
theorem En_torsion_eq_two_torsion {n : ℕ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point) (hP : P ∈ AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point)) :
    P + P = 0 := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨m, hm_pos, hmP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  have hfac : ∀ a : ℕ, 0 < a → ∃ k d : ℕ, 0 < d ∧ d % 2 = 1 ∧ a = 2 ^ k * d := by
    intro a ha
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases ha2 : a % 2 = 0
      · obtain ⟨a', rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
        obtain ⟨k, d, hd_pos, hd_odd, ha'⟩ := ih a' (by omega) (by omega)
        exact ⟨k + 1, d, hd_pos, hd_odd, by rw [ha', pow_succ']; ring⟩
      · exact ⟨0, a, ha, by omega, by simp⟩
  obtain ⟨k, d, hd_pos, hd_odd, hm_eq⟩ := hfac m hm_pos
  have hd2_pow : (2 ^ k) • (d • P) = 0 := by
    rw [← mul_nsmul, mul_comm d (2 ^ k), ← hm_eq]; exact hmP
  have hdP_two : (d • P) + (d • P) = 0 :=
    En_two_pow_torsion_is_two_torsion hnZ k (d • P) hd2_pow
  have h2P_d : d • (P + P) = 0 := by
    calc d • (P + P) = d • (2 • P) := by rw [two_nsmul]
      _ = (2 * d) • P := by rw [← mul_nsmul, mul_comm 2 d]
      _ = 2 • (d • P) := by rw [mul_comm 2 d, mul_nsmul]
      _ = (d • P) + (d • P) := two_nsmul (d • P)
      _ = 0 := hdP_two
  have hodd_vanish : ∀ d' : ℕ, d' % 2 = 1 → ∀ Q : (En (n : ℚ)).toAffine.Point,
      d' • Q = 0 → Q = 0 := by
    intro d' hd'_odd Q hd'Q
    induction d' using Nat.strong_induction_on generalizing Q with
    | ind d' ih =>
      rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
      · omega
      · by_cases hd'1 : d' = 1
        · subst hd'1; simpa using hd'Q
        · let q := d'.minFac
          have hq_prime : q.Prime := Nat.minFac_prime hd'1
          have hq_dvd : q ∣ d' := Nat.minFac_dvd d'
          have hq2 : q ≠ 2 := fun h2 => by
            rw [h2] at hq_dvd; obtain ⟨c, hc⟩ := hq_dvd; omega
          obtain ⟨d'', hd''_eq⟩ := hq_dvd
          have hd''_odd : d'' % 2 = 1 := by
            by_contra he
            have : 2 ∣ d' := by rw [hd''_eq]; exact dvd_mul_of_dvd_right (by omega : 2 ∣ d'') q
            omega
          have hq_dQ : q • (d'' • Q) = 0 := by
            rw [← mul_nsmul, mul_comm d'' q, ← hd''_eq]; exact hd'Q
          have hd''Q0 : d'' • Q = 0 :=
            En_no_odd_prime_torsion hnZ.ne' hq_prime hq2 (d'' • Q) hq_dQ
          exact ih d'' (by
            have hq2' : 2 ≤ q := hq_prime.two_le
            have hd''_pos : 0 < d'' := Nat.pos_of_mul_pos_left (hd''_eq ▸ hd'_pos)
            nlinarith) hd''_odd Q hd''Q0
  exact hodd_vanish d hd_odd (P + P) h2P_d

/-- **Exact Torsion Order of `E_n(ℚ)`**:
for every `n : ℕ` (`n ≠ 0`), `|E_n(ℚ)_tors| = 4`. -/
theorem card_torsion_En (n : ℕ) (hn : n ≠ 0) :
    Nat.card (AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point)) = 4 := by
  let e : AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point) ≃
      { P : (En (n : ℚ)).toAffine.Point // P + P = 0 } :=
    { toFun := fun P => ⟨P.1, En_torsion_eq_two_torsion hn P.1 P.2⟩
      invFun := fun P => ⟨P.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨2, by norm_num, by rw [two_nsmul]; exact P.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e]
  exact En_two_torsion_card (by exact_mod_cast hn : (n : ℚ) ≠ 0)

end ExactTorsionOrder

section TamagawaAndBsdFormula

/-- Local Tamagawa number `c_p(E_n)` at an odd prime `p` (`c_p = 4` if `p ∣ n`, else `1`). -/
def tamagawaOddPrime (n p : ℕ) : ℕ :=
  if p.Prime ∧ p ≠ 2 ∧ p ∣ n then 4 else 1

/-- Global Tamagawa product `∏ c_p(E_n) = c_2 * 4 ^ ω_odd(n)` parameterized by `c_2`. -/
def tamagawaProduct (n c2 : ℕ) : ℕ :=
  c2 * 4 ^ ((n.primeFactors.erase 2).card)

lemma tamagawaProduct_pos (n c2 : ℕ) (hc2 : 0 < c2) : 0 < tamagawaProduct n c2 := by
  unfold tamagawaProduct
  exact mul_pos hc2 (pow_pos (by norm_num) _)

/-- Exact rational **BSD Leading-Coefficient Formula** for `E_n`:
`L^(r)(E_n, 1) / r! = Ω * Reg * (∏ c_p) * |Sha| / |E_n(ℚ)_tors|^2`. -/
def SatisfiesBsdLeadingFormula (n c2 shaOrder : ℕ) (L_lead Ω Reg : ℝ) : Prop :=
  L_lead = Ω * Reg * (tamagawaProduct n c2 : ℝ) * (shaOrder : ℝ) /
    ((Nat.card (AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point)) : ℝ) ^ 2)

/-- For every `n ≠ 0`, `|E_n(ℚ)_tors|^2 = 16` in `ℝ`. -/
theorem bsd_torsion_sq_eq_sixteen (n : ℕ) (hn : n ≠ 0) :
    ((Nat.card (AddCommGroup.torsion ((En (n : ℚ)).toAffine.Point)) : ℝ) ^ 2) = 16 := by
  rw [card_torsion_En n hn]
  norm_num

/-- **Positivity of the BSD Leading Coefficient**:
if `E_n` satisfies the BSD leading-coefficient formula with `c_2 > 0`, `|Sha| > 0`,
`Ω > 0`, and `Reg > 0`, then `0 < L_lead`. -/
theorem bsd_leading_pos_of_formula {n c2 shaOrder : ℕ} {L_lead Ω Reg : ℝ}
    (hn : n ≠ 0)
    (hbsd : SatisfiesBsdLeadingFormula n c2 shaOrder L_lead Ω Reg)
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) (hReg : 0 < Reg) :
    0 < L_lead := by
  rw [hbsd, bsd_torsion_sq_eq_sixteen n hn]
  have htam : (0 : ℝ) < (tamagawaProduct n c2 : ℝ) := by
    exact_mod_cast tamagawaProduct_pos n c2 hc2
  have hshaR : (0 : ℝ) < (shaOrder : ℝ) := by exact_mod_cast hsha
  positivity

/-- BSD leading-coefficient positivity specialized to `E_34` (verified rank `2`). -/
theorem E34_bsd_leading_pos {c2 shaOrder : ℕ} {L_lead Ω : ℝ}
    (hbsd : SatisfiesBsdLeadingFormula 34 c2 shaOrder L_lead Ω
      (bsdRegulator 34 ![E34_P1, E34_P2]))
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) :
    0 < L_lead :=
  bsd_leading_pos_of_formula (by norm_num) hbsd hc2 hsha hΩ E34_regulator_pos

/-- BSD leading-coefficient positivity specialized to `E_41` (verified rank `2`). -/
theorem E41_bsd_leading_pos {c2 shaOrder : ℕ} {L_lead Ω : ℝ}
    (hbsd : SatisfiesBsdLeadingFormula 41 c2 shaOrder L_lead Ω
      (bsdRegulator 41 ![E41_P1, E41_P2]))
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) :
    0 < L_lead :=
  bsd_leading_pos_of_formula (by norm_num) hbsd hc2 hsha hΩ E41_regulator_pos

/-- BSD leading-coefficient positivity specialized to `E_65` (verified rank `2`). -/
theorem E65_bsd_leading_pos {c2 shaOrder : ℕ} {L_lead Ω : ℝ}
    (hbsd : SatisfiesBsdLeadingFormula 65 c2 shaOrder L_lead Ω
      (bsdRegulator 65 ![E65_P1, E65_P2]))
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) :
    0 < L_lead :=
  bsd_leading_pos_of_formula (by norm_num) hbsd hc2 hsha hΩ E65_regulator_pos

/-- BSD leading-coefficient positivity specialized to `E_1254` (verified rank `3`). -/
theorem E1254_bsd_leading_pos {c2 shaOrder : ℕ} {L_lead Ω : ℝ}
    (hbsd : SatisfiesBsdLeadingFormula 1254 c2 shaOrder L_lead Ω
      (bsdRegulator 1254 ![E1254_P1, E1254_P2, E1254_P3]))
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) :
    0 < L_lead :=
  bsd_leading_pos_of_formula (by norm_num) hbsd hc2 hsha hΩ E1254_regulator_pos

/-- BSD leading-coefficient positivity specialized to `E_29274` (verified rank `4`). -/
theorem E29274_bsd_leading_pos {c2 shaOrder : ℕ} {L_lead Ω : ℝ}
    (hbsd : SatisfiesBsdLeadingFormula 29274 c2 shaOrder L_lead Ω
      (bsdRegulator 29274 ![E29274_P1, E29274_P2, E29274_P3, E29274_P4]))
    (hc2 : 0 < c2) (hsha : 0 < shaOrder) (hΩ : 0 < Ω) :
    0 < L_lead :=
  bsd_leading_pos_of_formula (by norm_num) hbsd hc2 hsha hΩ E29274_regulator_pos

end TamagawaAndBsdFormula

end Bsd389a1
