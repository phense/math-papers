-- SPDX-License-Identifier: CC-BY-4.0
import MertensFareyLi.Core

/-!
Test the mathematical conventions separately from the library's aliases.
This file imports only the core. It neither instantiates RH nor adds a library theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

open Filter MeasureTheory MathPapers.MertensFareyLi
open scoped Asymptotics ArithmeticFunction.Moebius Topology

noncomputable section
namespace StatementCheck

def RH : Prop := ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ k : ℕ, s = -2 * (k + 1)) →
  s ≠ 1 → s.re = 1/2

def M (x : ℝ) : ℝ := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ)
def R (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n
def Q (x : ℝ) : ℝ := ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card

-- The zero term is omitted, and the partial sums run in natural order.
def converges (s : ℂ) : Prop :=
  ∃ z : ℂ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
    if n = 0 then (0 : ℂ) else (μ n : ℂ) / (n : ℂ) ^ s) atTop (𝓝 z)

def sigmaC : EReal := sInf (Real.toEReal '' {x : ℝ | converges x})

def A (N : ℕ) := ∑ q ∈ Finset.Icc 1 N, Nat.totient q
def shift (N i : ℕ) : ℝ := (Rat.fareyElem N i : ℝ) - (i : ℝ) / (A N : ℝ)
def D (N : ℕ) (x : ℝ) : ℝ :=
  (((Rat.fareyFinset N).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ x).card : ℝ) -
    (A N : ℝ) * x

def S₂ (N : ℕ) := ∑ i ∈ Finset.Icc 1 (A N), shift N i ^ 2
def S₁ (N : ℕ) := ∑ i ∈ Finset.Icc 1 (A N), |shift N i|
def I₂ (N : ℕ) := ∫ x in (0 : ℝ)..1, D N x ^ 2
def I₁ (N : ℕ) := ∫ x in (0 : ℝ)..1, |D N x|

abbrev Index := Σ ρ : Complex.ZetaZeroSupport, Fin (Complex.zetaZeroMult ρ)
def term (n : ℕ) (i : Index) : ℝ := (1 - (1 - 1 / (i.1 : ℂ)) ^ n : ℂ).re
def coeff (n : ℕ) := ∑' i : Index, term n i
def G (z : ℂ) := (1 - z)⁻¹ ^ 2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1 - z)⁻¹)

theorem count_eq (N : ℕ) : Rat.fareyCard N = A N := Rat.fareyCard_eq_sum_totient N
theorem disc_eq (N : ℕ) : Rat.fareyDiscrepancy N = D N := by
  funext x
  rw [Rat.fareyDiscrepancy_def, fareyCount_one_eq_fareyCard, count_eq, mul_comm,
    Rat.fareyCount_def]
  rfl

theorem shift_eq (N i : ℕ) : fareyDelta N i = shift N i := by
  rw [fareyDelta, count_eq]
  rfl

theorem s2_eq : fareyL2Sum = S₂ := by
  funext N
  simp only [fareyL2Sum, S₂, shift_eq, count_eq]

theorem s1_eq : fareyL1Sum = S₁ := by
  funext N
  simp only [fareyL1Sum, S₁, shift_eq, count_eq]

theorem i2_eq : fareyContL2 = I₂ := by
  funext N
  rw [fareyContL2, disc_eq]
  rfl

theorem i1_eq : fareyContL1 = I₁ := by
  funext N
  rw [fareyContL1, disc_eq]
  rfl

theorem r_eq : ArithmeticFunction.moebiusRecipPartialSum = R :=
  funext ArithmeticFunction.moebiusRecipPartialSum_def

theorem q_eq : squarefreeCount = Q := funext squarefreeCount_eq_card_filter_squarefree

example : List.TFAE
    [ RH
    , ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
        |M x| ≤ C * x ^ (1 / 2 + ε)
    , ∀ ε : ℝ, 0 < ε → R =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-(1/2 : ℝ) + ε)
    , sigmaC = ((1 / 2 : ℝ) : EReal)
    , ∀ s : ℂ, 1 / 2 < s.re → converges s
    , ∀ ε : ℝ, 0 < ε → S₂ =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 + ε)
    , ∀ ε : ℝ, 0 < ε → S₁ =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1/2 + ε)
    , ∀ ε : ℝ, 0 < ε → I₂ =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε)
    , ∀ ε : ℝ, 0 < ε → I₁ =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1/2 + ε)
    , ∀ n : ℕ, 1 ≤ n → 0 ≤ coeff n
    , ∀ n : ℕ, 1 ≤ n → 0 < coeff n
    , BddBelow (Set.range fun n : ℕ ↦ coeff n)
    ] := by
  rw [← s2_eq, ← s1_eq, ← i2_eq, ← i1_eq, ← r_eq]
  exact riemannHypothesis_tfae

example : ((1/2 : ℝ) : EReal) ≤ sigmaC := half_le_abscissaOfConv_moebius

example {C θ : ℝ} (hc : 0 ≤ C) (ht : 0 < θ) (ht' : θ < 1)
    (h : ∀ x : ℝ, 1 ≤ x → |M x| ≤ C * x ^ θ) {N : ℕ} (hn : 1 ≤ N) :
    |R N| ≤ C * (1 + 2/(1 - θ)) * (N : ℝ) ^ (θ - 1) := by
  rw [← r_eq]
  exact abs_moebiusRecipPartialSum_le_of_abs_mertens_le hc ht ht' h hn

example {C θ : ℝ} (hc : 0 ≤ C) (ht : 0 < θ) (ht' : θ ≤ 1)
    (h : ∀ N : ℕ, 1 ≤ N → |R N| ≤ C * (N : ℝ) ^ (θ - 1)) {x : ℝ} (hx : 1 ≤ x) :
    |M x| ≤ C * (1 + 1/θ) * x ^ θ := by
  rw [← r_eq] at h
  exact abs_mertens_le_of_abs_moebiusRecipPartialSum_le hc ht ht' h hx

example {x : ℝ} (hx : 0 ≤ x) :
    Q x = ∑ d ∈ Finset.Icc 1 (Nat.sqrt ⌊x⌋₊), (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) := by
  rw [← q_eq]
  exact squarefreeCount_eq_sum_moebius_floor_div_sq hx

example {x : ℝ} (hx : 1 ≤ x) : |Q x - 6 / Real.pi ^ 2 * x| ≤ 3 * Real.sqrt x := by
  rw [← q_eq]
  exact abs_squarefreeCount_sub_six_div_pi_sq_le_three_sqrt hx

example (rh : RH) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |Q x - 6 / Real.pi ^ 2 * x| ≤ C * x ^ ((2 / 5 : ℝ) + ε) := by
  rw [← q_eq]
  exact exists_abs_squarefreeCount_sub_le_two_fifths_of_rh rh he

example {r : ℚ} {N : ℕ} :
    r ∈ Rat.fareyFinset N ↔ (0 ≤ r ∧ r ≤ 1) ∧ r.den ≤ N := Rat.mem_fareyFinset

example {N i : ℕ} (h : 1 ≤ N) (hi : i ≤ A N) :
    D N (Rat.fareyElem N i : ℝ) = -(A N : ℝ) * shift N i := by
  rw [← count_eq] at hi
  rw [← disc_eq, ← count_eq, ← shift_eq]
  exact fareyDiscrepancy_fareyElem h hi

example {N : ℕ} (h : 1 ≤ N) : (N : ℝ) / 8 ≤ |D N (1 / (2 * (N : ℝ)))| := by
  rw [← disc_eq]
  exact abs_fareyDiscrepancy_inv_two_mul_ge h

example {N : ℕ} (h : 1 ≤ N) : ∫ x in (0 : ℝ)..1, D N x = -(1/2 : ℝ) := by
  rw [← disc_eq]
  exact integral_fareyDiscrepancy h

example {N : ℕ} (h : 1 ≤ N) : I₂ N = (A N : ℝ) * S₂ N + 1/3 := by
  rw [← i2_eq, ← count_eq, ← s2_eq]
  exact fareyContL2_eq_fareyCard_mul_fareyL2Sum_add h

example {N : ℕ} (h : 1 ≤ N) :
    (A N : ℝ) * S₂ N = (1/12 : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
      M ((N/a : ℕ) : ℝ) * M ((N/b : ℕ) : ℝ) *
        ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))) - 1) := by
  rw [← count_eq, ← s2_eq]
  exact franel_identity h

example {N : ℕ} (h : 2 ≤ N) : |M N| ≤ 2 * Real.pi * S₁ N := by
  rw [← s1_eq]
  exact abs_mertens_le_two_pi_mul_fareyL1Sum h

example {N : ℕ} (h : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, (D N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      -((M N : ℂ) / (2 * Real.pi * Complex.I)) := by
  rw [← disc_eq]
  exact integral_fareyDiscrepancy_mul_exp h

example {N : ℕ} (h : 1 ≤ N) : |M N| ≤ 2 * Real.pi * I₁ N := by
  rw [← i1_eq]
  exact abs_mertens_le_two_pi_mul_fareyContL1 h

example (n : ℕ) : Summable (term n) := summable_liRealTerm n
example (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i : Index,
    |term n i| ≤ C * (‖(i.1 : ℂ)‖ ^ 2)⁻¹ := abs_liRealTerm_le n
example (n : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ S : Finset Index,
    (∀ i : Index, |(i.1 : ℂ).im| ≤ T → i ∈ S) →
    |∑ i ∈ S, term n i - coeff n| < ε := tendsto_sum_liRealTerm_im_le n
example (n : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ S : Finset Index,
    (∀ i : Index, ‖(i.1 : ℂ)‖ ≤ T → i ∈ S) →
    |∑ i ∈ S, term n i - coeff n| < ε := tendsto_sum_liRealTerm_norm_le n
example : coeff 0 = 0 := liCoeff_zero
example : coeff 1 = 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 :=
  liCoeff_one_eq
example : (45 : ℝ)/2000 < coeff 1 ∧ coeff 1 < 47/2000 :=
  ⟨liCoeff_one_gt_bound, liCoeff_one_lt_bound⟩
example : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ
    fun n ↦ (coeff (n+1) : ℂ)) 0 := hasFPowerSeriesAt_liGeneratingFun
example (n : ℕ) : (coeff (n+1) : ℂ) = iteratedDeriv n G 0 / (n.factorial : ℂ) :=
  liCoeff_succ_eq_iteratedDeriv n
example (rh : RH) {n : ℕ} (hn : 1 ≤ n) : 0 < coeff n := liCoeff_pos_of_rh rh hn
example (h : ¬ RH) (B : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ coeff n < B := exists_liCoeff_lt_of_not_rh h B

end StatementCheck
end
