module

public import VonKochPrimeError.SingleSign
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
import PaperLib.NumberTheory.LSeries.ChebyshevPsi1

/-!
# Uniform estimates for the first Riesz mean in a zero-free strip

Absolute convergence at x = 1 supplies a single constant for all
exponents β between 1/2 and 1, including the trivial starting line.
The resulting derivative estimate loses no logarithms.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma ordinate_le {β : ℝ} (h : QuasiRiemannHypothesis β)
    (i : Complex.ZetaZeroIdx) : (Complex.zetaZeroVal i).re ≤ β := by
  have hs := Complex.zetaZeroVal_mem_criticalStrip i
  have hz := Complex.zetaEntireCompletion_zetaZeroVal i
  have h₀ := Complex.zetaZeroVal_ne_zero i
  have h₁ : Complex.zetaZeroVal i ≠ 1 := fun e => by simp [e] at hs
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h₀ h₁] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
  exact h _ hs.1 hs.2.1 (by rw [riemannZeta_def_of_ne_zero h₀,he,zero_div])

private def term (x : ℝ) (i : Complex.ZetaZeroIdx) : ℂ :=
  (x:ℂ) ^ (Complex.zetaZeroVal i + 1) / (Complex.zetaZeroVal i * (Complex.zetaZeroVal i + 1))

private def mass : ℝ := ∑' i, ‖term 1 i‖

private lemma zero_sum {β x : ℝ} (h : QuasiRiemannHypothesis β) (hx : 1 ≤ x) :
    |(∑' i, term x i).re| ≤ (x ^ β * x) * mass := by
  have hx₀ : 0 < x := by linarith
  have hi : Summable (term x) := PaperLib.LSeries.summable_psi1_zeroTerm hx₀
  have hj : Summable (term 1) := PaperLib.LSeries.summable_psi1_zeroTerm one_pos
  have ht (i : Complex.ZetaZeroIdx) : ‖term x i‖ ≤ (x ^ β * x) * ‖term 1 i‖ := by
    unfold term
    rw [norm_div,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx₀,
      Complex.norm_cpow_eq_rpow_re_of_pos one_pos,one_rpow,← mul_div_assoc,mul_one,
      Complex.add_re,Complex.one_re,rpow_add_one hx₀.ne']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hx (ordinate_le h i)) hx₀.le) (norm_nonneg _)
  unfold mass
  rw [← tsum_mul_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hi.norm).trans
    (hi.norm.tsum_le_tsum ht (hj.norm.mul_left _)))

/-- The constant is independent of the strip. This also covers β = 1,
for which the zero condition follows from its definition. -/
theorem strip_primitive :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, 0 ≤ β → QuasiRiemannHypothesis β →
    ∀ x : ℝ, 2 ≤ x → |(∫ t in (0:ℝ)..x, psi t) - x^2/2| ≤ B * (x ^ β * x) := by
  let d := (logDeriv riemannZeta (-1)).re
  let l := log (2 * π)
  have hm : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨mass + |l| + |d| + 1,by positivity,fun β hb h x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hx' : 1 ≤ x := by linarith
  have ht : |1/2 * log ((x+1)/(x-1)) + x/2 * log (1-x⁻¹^2)| ≤ 1 :=
    (PaperLib.LSeries.abs_trivialZeroTerm_le hx).trans ((div_le_one hx₀).mpr hx)
  have he := zero_sum h hx'
  have hg : x ≤ x^β*x := le_mul_of_one_le_left hx₀.le (one_le_rpow hx' hb)
  have hl : |x * l| ≤ |l| * (x^β*x) := by
    rw [abs_mul,abs_of_pos hx₀,mul_comm x]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have hd : |d| ≤ |d| * (x^β*x) := le_mul_of_one_le_right (abs_nonneg _) (hx'.trans hg)
  rw [PaperLib.LSeries.chebyshev_psi1_explicit_formula (by linarith : 1 < x)]
  change |x^2/2 - (∑' i, term x i).re - x*l + d -
    (1/2 * log ((x+1)/(x-1)) + x/2 * log (1-x⁻¹^2)) - x^2/2| ≤ _
  rw [abs_le] at ht he hl ⊢
  constructor <;> linarith [le_abs_self d,neg_le_abs d]

/-- A common power bound for the weighted prime Riesz means. -/
theorem strip_riesz :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, 1/2 ≤ β → QuasiRiemannHypothesis β →
    ∀ x : ℝ, 200000000 ≤ x → |x^2/2 - riesz x| ≤ B * (x ^ β * x) := by
  obtain ⟨B,hB,h⟩ := strip_primitive
  refine ⟨B+3,by positivity,fun β hb hq x hx => ?_⟩
  have hx₀ : 0 ≤ x := by linarith
  have hs : √x ≤ x ^ β := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) hb
  have hg := mul_le_mul_of_nonneg_left hs hx₀
  have hv := mul_nonneg hx₀ (sqrt_nonneg x)
  obtain ⟨hl,hu⟩ := integrated_bias hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h β (by linarith) hq x (by linarith))
  obtain ⟨h₃,h₄⟩ := riesz_loss (by linarith : 2 ≤ x)
  have h₅ := mul_le_mul_of_nonneg_left (loss_small hx) hx₀
  rw [abs_le]
  constructor <;> linarith

theorem strip_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1/2 ≤ β → QuasiRiemannHypothesis β →
    ∀ u : ℝ, 200000000 ≤ exp u →
    |1 - accumulate rate u| ≤ C * exp ((β-1)*u) := by
  obtain ⟨B,hB,h⟩ := strip_riesz
  refine ⟨2*B,by positivity,fun β hb hq u hu => ?_⟩
  have he : exp ((β-1)*u) = (exp u)^β / exp u := by
    rw [← rpow_sub_one (exp_pos u).ne',rpow_def_of_pos (exp_pos u),log_exp,mul_comm]
  rw [rate_eq,he,abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp (h β hb hq _ hu)
  have hp := exp_pos u
  constructor <;> field_simp <;> linarith

/-- The same Lipschitz bound works throughout a half-line. -/
theorem strip_control :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1/2 ≤ β → β ≤ 1 → QuasiRiemannHypothesis β →
    ∀ a : ℝ, 200000000 ≤ exp a → ∀ s t : ℝ, a ≤ s → a ≤ t →
    |residual s - residual t| ≤ C * exp ((β-1)*a) * |s-t| := by
  obtain ⟨C,hC,h⟩ := strip_rate
  refine ⟨C,hC,fun β hl hr hq a ha s t hs ht => ?_⟩
  have hd (u : ℝ) (hu : u ∈ Ici a) : ‖deriv residual u‖ ≤ C * exp ((β-1)*a) := by
    rw [(residual_deriv u).deriv,Real.norm_eq_abs]
    refine (h β hl hq u (ha.trans (exp_le_exp.mpr hu))).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (by linarith))) hC.le
  simpa only [Real.norm_eq_abs] using (convex_Ici a).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (residual_deriv u).differentiableAt) hd ht hs

theorem strip_sample :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1/2 ≤ β → β ≤ 1 → QuasiRiemannHypothesis β →
    ∀ P t : ℝ, 0 ≤ P → 200000000 ≤ exp (t-P) →
    |sample P t - P| ≤ C * P * exp ((β-1)*(t-P)) := by
  obtain ⟨C,hC,h⟩ := strip_control
  refine ⟨C,hC,fun β hl hr hq P t hp ht => ?_⟩
  have he := h β hl hr hq _ ht t (t-P) (by linarith) le_rfl
  rw [residual_sub,sub_sub_cancel,abs_of_nonneg hp,abs_sub_comm P] at he
  exact he.trans_eq (by ring)

end
end MathPapers.VonKochPrimeError.Single
