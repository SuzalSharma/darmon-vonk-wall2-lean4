import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import Bsd389a1.TwoDescentMap

/-!
# Kernel of `alphaHom`, Dual-Isogeny Image, and Finite Support `Q(S, 2)`

Building on `TwoDescentMap.lean` and `TwoIsogeny.lean`, we prove the two core
structural pillars of 2-descent and the Weak Mordell–Weil Theorem on `E_n : y^2 = x^3 - n^2 x`:
1. `2 * E_n(ℚ) ⊆ ker(alphaHom)` and `im(φ̂) ⊆ ker(alphaHom)`, inducing the
   exact quotient homomorphism `alphaQuotientHom : E_n(ℚ) / 2 E_n(ℚ) →+ Additive SqClass`.
2. Finite-support theorem: for every `n : ℤ` (`n ≠ 0`), every rational point `(x, y)` on `E_n`
   with `x ≠ 0`, and every prime `p ∤ 2n`, `padicValRat p x` is even; hence
   `im(alphaHom)` lands in the finite subgroup `Q_S_2 (supportPrimes n) ≤ ℚˣ / (ℚˣ)²`,
   proving finiteness of the image `E_n(ℚ) / ker(alphaHom)`.
-/

namespace Bsd389a1

open WeierstrassCurve

section KernelAndQuotient

/-- The subgroup `2 * E_n(ℚ) = { Q + Q | Q ∈ E_n(ℚ) }`. -/
def doubleSubgroup (n : ℚ) : AddSubgroup (En n).toAffine.Point where
  carrier := { P | ∃ Q : (En n).toAffine.Point, P = Q + Q }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
    exact ⟨Q₁ + Q₂, by abel⟩
  neg_mem' := by
    rintro _ ⟨Q, rfl⟩
    exact ⟨-Q, by abel⟩

/-- Every element of `SqClass` has order dividing `2` (`c * c = 1`). -/
private lemma sqClass_mul_self (c : SqClass) : c * c = 1 := by
  induction c using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, (sq u).symm⟩

/-- Every double `Q + Q` lies in `ker(alphaHom)`. -/
theorem two_mul_mem_ker_alphaHom {n : ℚ} (hn : n ≠ 0) (Q : (En n).toAffine.Point) :
    Q + Q ∈ (alphaHom hn).ker := by
  rw [AddMonoidHom.mem_ker, map_add]
  change Additive.ofMul ((alphaHom hn Q).toMul * (alphaHom hn Q).toMul) = 0
  rw [sqClass_mul_self]
  rfl

/-- Inclusion `2 * E_n(ℚ) ≤ ker(alphaHom)`. -/
theorem doubleSubgroup_le_ker_alphaHom {n : ℚ} (hn : n ≠ 0) :
    doubleSubgroup n ≤ (alphaHom hn).ker := by
  rintro P ⟨Q, rfl⟩
  exact two_mul_mem_ker_alphaHom hn Q

/-- Exact quotient homomorphism `E_n(ℚ) / 2 E_n(ℚ) →+ Additive (ℚˣ / (ℚˣ)²)`. -/
noncomputable def alphaQuotientHom {n : ℚ} (hn : n ≠ 0) :
    ((En n).toAffine.Point ⧸ doubleSubgroup n) →+ Additive SqClass :=
  QuotientAddGroup.lift (doubleSubgroup n) (alphaHom hn) (doubleSubgroup_le_ker_alphaHom hn)

@[simp]
theorem alphaQuotientHom_mk {n : ℚ} (hn : n ≠ 0) (P : (En n).toAffine.Point) :
    alphaQuotientHom hn (QuotientAddGroup.mk P) = alphaHom hn P :=
  rfl

end KernelAndQuotient

section DualIsogenyImage

/-- The 2-isogenous dual curve `E'_n : Y^2 = X^3 + 4 * n^2 * X` over `ℚ`. -/
def EnDual (n : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 4 * n ^ 2
  a₆ := 0

/-- Discriminant of `E'_n`: `Δ(E'_n) = -4096 * n^6`. -/
theorem EnDual_discriminant (n : ℚ) : (EnDual n).Δ = -4096 * n ^ 6 := by
  simp [EnDual, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma EnDual_equation_iff (n X Y : ℚ) :
    (EnDual n).toAffine.Equation X Y ↔ Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [EnDual, WeierstrassCurve.toAffine]
  constructor <;> intro h <;> linarith

lemma EnDual_disc_ne_zero {n : ℚ} (hn : n ≠ 0) : (EnDual n).Δ ≠ 0 := by
  rw [EnDual_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hn)

lemma EnDual_nonsingular_of_eq {n X Y : ℚ} (hn : n ≠ 0)
    (heq : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) :
    (EnDual n).toAffine.Nonsingular X Y := by
  have hΔ : (EnDual n).toAffine.Δ ≠ 0 := by simpa [EnDual] using EnDual_disc_ne_zero hn
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((EnDual_equation_iff n X Y).mpr heq)

lemma EnDual_Y_ne_zero {n X Y : ℚ} (hn : n ≠ 0) (hX : X ≠ 0)
    (hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X) : Y ≠ 0 := by
  intro hY
  rw [hY, zero_pow two_ne_zero] at hcurve
  have hfac : X * (X ^ 2 + 4 * n ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with rfl | hsum
  · exact hX rfl
  · have hpos : 0 < X ^ 2 + 4 * n ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg X) (mul_pos (by norm_num) (sq_pos_of_ne_zero hn))
    linarith

/-- Point-level dual 2-isogeny `φ̂ : E'_n(ℚ) → E_n(ℚ)`. -/
def phiHatPoint {n : ℚ} (hn : n ≠ 0) :
    (EnDual n).toAffine.Point → (En n).toAffine.Point
  | .zero => 0
  | .some X Y h =>
      if hX : X = 0 then 0
      else .some (phiHatX n X Y) (phiHatY n X Y)
        (En_nonsingular_of_eq hn (phiHat_on_curve hX ((EnDual_equation_iff n X Y).mp h.1)))

/-- Every point in `im(φ̂)` lies in `ker(alphaHom)` (`im(φ̂) ⊆ ker(α_n)`). -/
theorem phiHatPoint_mem_ker_alphaHom {n : ℚ} (hn : n ≠ 0)
    (Q : (EnDual n).toAffine.Point) :
    phiHatPoint hn Q ∈ (alphaHom hn).ker := by
  rw [AddMonoidHom.mem_ker]
  rcases Q with _ | ⟨X, Y, h⟩
  · simp [phiHatPoint]
  · by_cases hX : X = 0
    · simp [phiHatPoint, hX]
    · have hcurve : Y ^ 2 = X ^ 3 + 4 * n ^ 2 * X := (EnDual_equation_iff n X Y).mp h.1
      have hY : Y ≠ 0 := EnDual_Y_ne_zero hn hX hcurve
      have hX_hat : phiHatX n X Y = (Y / (2 * X)) ^ 2 := by
        simp only [phiHatX]
        field_simp [hX]
        norm_num
      have hX_hat_ne0 : phiHatX n X Y ≠ 0 := by
        rw [hX_hat]
        exact pow_ne_zero 2 (div_ne_zero hY (mul_ne_zero two_ne_zero hX))
      have hpt : phiHatPoint hn (.some X Y h) =
          .some (phiHatX n X Y) (phiHatY n X Y)
            (En_nonsingular_of_eq hn (phiHat_on_curve hX hcurve)) := by
        simp [phiHatPoint, hX]
      rw [hpt]
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 (alpha n _) (alpha_ne_zero n _))) = 0
      have hmk : (QuotientGroup.mk (Units.mk0 (alpha n (.some (phiHatX n X Y) (phiHatY n X Y)
          (En_nonsingular_of_eq hn (phiHat_on_curve hX hcurve)))) (alpha_ne_zero n _)) :
          SqClass) = 1 := by
        rw [QuotientGroup.eq_one_iff, sqSubgroup_mem_iff, Units.val_mk0,
            alpha_some_ne_zero hX_hat_ne0, hX_hat]
        exact ⟨Y / (2 * X), div_ne_zero hY (mul_ne_zero two_ne_zero hX), by ring⟩
      rw [hmk]
      rfl

end DualIsogenyImage

section FiniteSupport

private lemma padicValRat_int_eq_zero_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hp : ¬ (p : ℤ) ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_int_multiplicity, multiplicity_eq_zero_of_not_dvd hp, Nat.cast_zero]

private lemma not_eq_sq_of_padicValRat_ne_zero {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hvn : padicValRat p (n : ℚ) = 0) {x : ℚ} (hvx : padicValRat p x ≠ 0) :
    x ^ 2 ≠ (n : ℚ) ^ 2 := by
  intro hsq
  have h2 : padicValRat p (x ^ 2) = padicValRat p ((n : ℚ) ^ 2) := by rw [hsq]
  simp only [padicValRat.pow, hvn, mul_zero] at h2
  omega

/-- **Finite-support valuation theorem**: for any nonzero integer `n`, any rational point
`(x, y)` on `E_n : y^2 = x^3 - n^2 * x` with `x ≠ 0`, and any prime `p ∤ n` (in particular `p ∤ 2n`),
the `p`-adic valuation `padicValRat p x` is even (`v_p(x) ≡ 0 mod 2`). -/
theorem even_padicValRat_of_curve {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ (p : ℤ) ∣ n) {x y : ℚ} (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    Even (padicValRat p x) := by
  have : Fact p.Prime := ⟨hp⟩
  have hvn : padicValRat p (n : ℚ) = 0 := padicValRat_int_eq_zero_of_not_dvd hp_ndvd
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rcases lt_trichotomy (padicValRat p x) 0 with hvx_neg | hvx_zero | hvx_pos
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, zero_pow two_ne_zero] at hcurve
      have hfac : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hdiff
      · exact hx rfl
      · exact not_eq_sq_of_padicValRat_ne_zero hvn hvx_neg.ne (sub_eq_zero.mp hdiff)
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have hsum_ne : x ^ 3 + -((n : ℚ) ^ 2 * x) ≠ 0 := by
      rw [← sub_eq_add_neg, ← hcurve]
      exact hy2
    have hlt : padicValRat p (x ^ 3) < padicValRat p (-((n : ℚ) ^ 2 * x)) := by
      rw [padicValRat.neg, padicValRat.mul (pow_ne_zero 2 hnQ) hx, padicValRat.pow,
          padicValRat.pow, hvn]
      omega
    have hval := padicValRat.add_eq_of_lt hsum_ne (pow_ne_zero 3 hx)
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hnQ) hx)) hlt
    have hval_y : padicValRat p (y ^ 2) = 3 * padicValRat p x := by
      calc
        padicValRat p (y ^ 2) = padicValRat p (x ^ 3 + -((n : ℚ) ^ 2 * x)) := by
          rw [hcurve, sub_eq_add_neg]
        _ = padicValRat p (x ^ 3) := hval
        _ = 3 * padicValRat p x := by simp
    rw [padicValRat.pow] at hval_y
    exact ⟨padicValRat p y - padicValRat p x, by omega⟩
  · exact ⟨0, by omega⟩
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, zero_pow two_ne_zero] at hcurve
      have hfac : x * (x ^ 2 - (n : ℚ) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hdiff
      · exact hx rfl
      · exact not_eq_sq_of_padicValRat_ne_zero hvn hvx_pos.ne' (sub_eq_zero.mp hdiff)
    have hdiff_ne : -((n : ℚ) ^ 2) + x ^ 2 ≠ 0 := by
      intro h0
      apply hy
      have hy2 : y ^ 2 = 0 := by
        rw [hcurve]
        linear_combination x * h0
      exact sq_eq_zero_iff.mp hy2
    have hlt : padicValRat p (-((n : ℚ) ^ 2)) < padicValRat p (x ^ 2) := by
      rw [padicValRat.neg, padicValRat.pow, padicValRat.pow, hvn]
      omega
    have hval_diff : padicValRat p (x ^ 2 - (n : ℚ) ^ 2) = 0 := by
      calc
        padicValRat p (x ^ 2 - (n : ℚ) ^ 2) = padicValRat p (-((n : ℚ) ^ 2) + x ^ 2) := by
          ring_nf
        _ = padicValRat p (-((n : ℚ) ^ 2)) :=
          padicValRat.add_eq_of_lt hdiff_ne (neg_ne_zero.mpr (pow_ne_zero 2 hnQ))
            (pow_ne_zero 2 hx) hlt
        _ = 0 := by simp [hvn]
    have hdiff_ne' : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using hdiff_ne
    have hval_y : padicValRat p (y ^ 2) = padicValRat p x := by
      calc
        padicValRat p (y ^ 2) = padicValRat p (x * (x ^ 2 - (n : ℚ) ^ 2)) := by
          rw [hcurve]
          ring_nf
        _ = padicValRat p x + padicValRat p (x ^ 2 - (n : ℚ) ^ 2) :=
          padicValRat.mul hx hdiff_ne'
        _ = padicValRat p x := by rw [hval_diff, add_zero]
    rw [padicValRat.pow] at hval_y
    exact ⟨padicValRat p y, by omega⟩

/-- Corollary in modular form: `padicValRat p x % 2 = 0` for every prime `p ∤ 2n`. -/
theorem padicValRat_emod_two_of_curve {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ (p : ℤ) ∣ 2 * n) {x y : ℚ} (hx : x ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    padicValRat p x % 2 = 0 := by
  have hp_n : ¬ (p : ℤ) ∣ n := fun h => hp_ndvd (dvd_mul_of_dvd_right h 2)
  exact Int.even_iff.mp (even_padicValRat_of_curve hn hp hp_n hx hcurve)

/-- Every rational point `P` on `E_n` has even `p`-adic valuation at `α(P)` for all `p ∤ 2n`. -/
theorem even_padicValRat_alpha {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hp_ndvd : ¬ (p : ℤ) ∣ 2 * n) (P : (En (n : ℚ)).toAffine.Point) :
    Even (padicValRat p (alpha (n : ℚ) P)) := by
  rcases P with _ | ⟨x, y, hns⟩
  · rw [show (Affine.Point.zero : (En (n : ℚ)).toAffine.Point) = 0 from rfl, alpha_zero]
    simp
  · by_cases hx : x = 0
    · subst hx
      rw [alpha_some_zero]
      simp
    · rw [alpha_some_ne_zero hx]
      have hp_n : ¬ (p : ℤ) ∣ n := fun h => hp_ndvd (dvd_mul_of_dvd_right h 2)
      exact even_padicValRat_of_curve hn hp hp_n hx ((En_equation_iff (n : ℚ) x y).mp hns.1)

end FiniteSupport

section Q_S_2_Finiteness

/-- The `p`-adic valuation parity homomorphism `ℚˣ / (ℚˣ)² →* Multiplicative (ZMod 2)`
(trivial when `¬ p.Prime`). -/
noncomputable def padicParity (p : ℕ) : SqClass →* Multiplicative (ZMod 2) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    QuotientGroup.lift sqSubgroup
      { toFun := fun u => Multiplicative.ofAdd ((padicValRat p (u : ℚ) : ZMod 2))
        map_one' := by simp
        map_mul' := fun u v => by
          rw [← ofAdd_add]
          congr 1
          simp [padicValRat.mul u.ne_zero v.ne_zero] }
      (by
        rintro u ⟨s, rfl⟩
        change Multiplicative.ofAdd ((padicValRat p ((s : ℚ) ^ 2) : ZMod 2)) = 1
        rw [padicValRat.pow]
        have hzero : (((2 : ℕ) * padicValRat p (s : ℚ) : ℤ) : ZMod 2) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul]
        rw [hzero]
        rfl)
  else 1

lemma padicParity_mk_eq_one_iff {p : ℕ} (hp : p.Prime) (u : ℚˣ) :
    padicParity p (QuotientGroup.mk u) = 1 ↔ Even (padicValRat p (u : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [padicParity, hp, ↓reduceDIte, QuotientGroup.lift_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  change (Multiplicative.ofAdd ((padicValRat p (u : ℚ) : ZMod 2)) = 1) ↔ _
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_exists_two_nsmul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- The finite-support subgroup `ℚ(S, 2) ≤ ℚˣ / (ℚˣ)²` of square classes unramified
(having even `p`-adic valuation) outside `S : Finset ℕ`. -/
def Q_S_2 (S : Finset ℕ) : Subgroup SqClass where
  carrier := { c | ∀ p : ℕ, p.Prime → p ∉ S → padicParity p c = 1 }
  mul_mem' := fun ha hb p hp hpS => by simp [map_mul, ha p hp hpS, hb p hp hpS]
  one_mem' := fun p _ _ => by simp
  inv_mem' := fun ha p hp hpS => by simp [map_inv, ha p hp hpS]

/-- Support set `S = { p prime | p ∣ 2 * n }` as a `Finset ℕ`. -/
def supportPrimes (n : ℤ) : Finset ℕ :=
  (2 * n).natAbs.primeFactors

private lemma not_mem_supportPrimes_imp_not_dvd {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ supportPrimes n) : ¬ (p : ℤ) ∣ 2 * n := by
  intro hdvd
  apply hpS
  rw [supportPrimes, Nat.mem_primeFactors]
  refine ⟨hp, ?_, by omega⟩
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact hdvd

/-- **Image containment theorem**: `im(alphaHom)` lands inside `Q_S_2 (supportPrimes n)`. -/
theorem alphaHom_mem_Q_S_2 {n : ℤ} (hn : n ≠ 0) (P : (En (n : ℚ)).toAffine.Point) :
    (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) P).toMul ∈ Q_S_2 (supportPrimes n) := by
  intro p hp hpS
  change padicParity p (QuotientGroup.mk _) = 1
  rw [padicParity_mk_eq_one_iff hp]
  exact even_padicValRat_alpha hn hp (not_mem_supportPrimes_imp_not_dvd hn hp hpS) P

/-- Quotient-map version: `alphaQuotientHom` lands inside `Q_S_2 (supportPrimes n)`. -/
theorem alphaQuotientHom_mem_Q_S_2 {n : ℤ} (hn : n ≠ 0)
    (P : (En (n : ℚ)).toAffine.Point ⧸ doubleSubgroup (n : ℚ)) :
    (alphaQuotientHom (by exact_mod_cast hn : (n : ℚ) ≠ 0) P).toMul ∈
      Q_S_2 (supportPrimes n) := by
  induction P using QuotientAddGroup.induction_on with
  | H Q =>
    rw [alphaQuotientHom_mk]
    exact alphaHom_mem_Q_S_2 hn Q

private noncomputable def sqClassSign (c : SqClass) : Bool :=
  Quotient.liftOn' c (fun u : ℚˣ => decide (0 < (u : ℚ))) (by
    intro u v huv
    change (QuotientGroup.leftRel sqSubgroup) u v at huv
    rw [QuotientGroup.leftRel_apply] at huv
    obtain ⟨s, hs⟩ := huv
    have huv' : (v : ℚ) = (u : ℚ) * (s : ℚ) ^ 2 := by
      have := congrArg (fun x : ℚˣ => (u : ℚ) * (x : ℚ)) hs
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] at this
      have hmul : (v : ℚ) = (u : ℚ) * ((u : ℚ)⁻¹ * (v : ℚ)) := by field_simp [u.ne_zero]
      rw [hmul, this]
      simp [sq]
    have hs2 : 0 < (s : ℚ) ^ 2 := sq_pos_of_ne_zero s.ne_zero
    simp only [decide_eq_decide]
    rw [huv', mul_pos_iff_of_pos_right hs2])

private noncomputable def qS2Signature (S : Finset ℕ) (c : Q_S_2 S) :
    Bool × (S → Multiplicative (ZMod 2)) :=
  (sqClassSign c.1, fun p => padicParity p.1 c.1)

private lemma qS2Signature_injective (S : Finset ℕ) :
    Function.Injective (qS2Signature S) := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hsig
  ext1
  obtain ⟨hsign, hpar⟩ := Prod.ext_iff.mp hsig
  induction c₁ using QuotientGroup.induction_on with
  | H u =>
    induction c₂ using QuotientGroup.induction_on with
    | H v =>
      rw [QuotientGroup.eq, sqSubgroup_mem_iff]
      have hsgn : decide (0 < (u : ℚ)) = decide (0 < (v : ℚ)) := hsign
      have hw_pos : 0 ≤ ((u⁻¹ * v : ℚˣ) : ℚ) := by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        rcases lt_trichotomy (0 : ℚ) (u : ℚ) with hu | hu | hu
        · have hv : 0 < (v : ℚ) := by
            have : decide (0 < (v : ℚ)) = true := by rw [← hsgn]; simp [hu]
            exact decide_eq_true_iff.mp this
          exact (mul_pos (inv_pos.mpr hu) hv).le
        · exact absurd hu.symm u.ne_zero
        · have hv : (v : ℚ) < 0 := by
            have : decide (0 < (v : ℚ)) = false := by rw [← hsgn]; simp [hu.not_gt]
            exact lt_of_le_of_ne (not_lt.mp (decide_eq_false_iff_not.mp this)) v.ne_zero
          exact (mul_pos_of_neg_of_neg (inv_lt_zero.mpr hu) hv).le
      have hw_even : ∀ p : ℕ, p.Prime → Even (padicValRat p ((u⁻¹ * v : ℚˣ) : ℚ)) := by
        intro p hp
        rw [← padicParity_mk_eq_one_iff hp, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            map_mul, map_inv, inv_mul_eq_one]
        by_cases hpS : p ∈ S
        · exact congrFun hpar ⟨p, hpS⟩
        · rw [hc₁ p hp hpS, hc₂ p hp hpS]
      obtain ⟨r, hr⟩ := Rat.isSquare_iff_even_factorization.mpr ⟨hw_pos, hw_even⟩
      have hr0 : r ≠ 0 := by
        intro hr0
        rw [hr0, mul_zero] at hr
        exact (u⁻¹ * v).ne_zero hr
      refine ⟨r, hr0, ?_⟩
      simpa [sq] using hr

/-- **Finiteness of `ℚ(S, 2)`**: for any finite set of primes `S : Finset ℕ`,
`Q_S_2 S` is a finite group (injecting into `Bool × (S → ZMod 2)`). -/
theorem finite_Q_S_2 (S : Finset ℕ) : Finite (Q_S_2 S) :=
  Finite.of_injective (qS2Signature S) (qS2Signature_injective S)

/-- **Weak Mordell–Weil finiteness step**: for any `n : ℤ` (`n ≠ 0`),
the image of `alphaHom : E_n(ℚ) →+ Additive (ℚˣ / (ℚˣ)²)` is finite. -/
theorem finite_range_alphaHom {n : ℤ} (hn : n ≠ 0) :
    Finite (Set.range (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0))) := by
  have : Finite (Q_S_2 (supportPrimes n)) := finite_Q_S_2 (supportPrimes n)
  let f : Set.range (alphaHom (by exact_mod_cast hn : (n : ℚ) ≠ 0)) →
      Q_S_2 (supportPrimes n) :=
    fun y => ⟨y.1.toMul, by
      obtain ⟨P, hP⟩ := y.2
      exact hP ▸ alphaHom_mem_Q_S_2 hn P⟩
  refine Finite.of_injective f ?_
  intro y₁ y₂ h
  have hval : (f y₁ : SqClass) = (f y₂ : SqClass) := congrArg Subtype.val h
  exact Subtype.ext (Additive.toMul.injective hval)

end Q_S_2_Finiteness

end Bsd389a1
