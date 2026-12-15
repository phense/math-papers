module

public import OneSidedSmoothing.Angular
public import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower

/-!
# The half-line first moment is an additive Fourier integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

def cosKernel (x t : ℝ) := (1-cos (x*t))/t^2

def realLoss (μ : Measure ℝ) (t : ℝ) := (1-(charFun μ t).re)/t^2

variable {μ : Measure ℝ} {a : ℝ}

theorem cosKernel_nonneg (x t : ℝ) : 0 ≤ cosKernel x t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

theorem cosKernel_int (x : ℝ) :
    IntegrableOn (cosKernel x) (Ioi 0) ∧ (∫ t in Ioi 0, cosKernel x t) = |x| * (π/2) := by
  have he : EqOn (cosKernel x) (fun t : ℝ ↦ t ^ (-((1:ℝ)+1)) * (1 - cos (x * t))) (Ioi 0) := by
    intro t ht
    dsimp only [cosKernel]
    rw [rpow_neg (mem_Ioi.mp ht).le,one_add_one_eq_two,rpow_two]
    ring
  rw [integrableOn_congr_fun he measurableSet_Ioi,setIntegral_congr_fun measurableSet_Ioi he]
  refine ⟨TauCeti.integrableOn_rpow_neg_mul_one_sub_cos zero_lt_one (by norm_num),?_⟩
  rw [TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos zero_lt_one (by norm_num)]
  norm_num [Gamma_two]

theorem averaged_cos [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ x, cosKernel x t ∂μ) = realLoss μ t := by
  have hi : Integrable (wave t) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun x ↦ by simp)
  have he (x : ℝ) : cos (x*t) = (wave t x).re := by
    rw [wave,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,mul_comm]
  unfold cosKernel realLoss
  simp only [he]
  rw [integral_div,integral_sub (integrable_const _) (show Integrable (fun x ↦ (wave t x).re) μ from hi.re),integral_const,
    probReal_univ,one_smul,show (∫ x, (wave t x).re ∂μ) =
      (∫ x, wave t x ∂μ).re from integral_re hi, charFun_apply_real]
  rfl

theorem realLoss_int (h : LawAt μ a) :
    IntegrableOn (realLoss μ) (Ioi 0) ∧
    (∫ t in Ioi 0, realLoss μ t) = a * (π/2) := by
  have := h.1
  have hi : Integrable (Function.uncurry cosKernel) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff ?_).mpr ⟨ae_of_all _ (fun x ↦ (cosKernel_int x).1),?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry cosKernel
      fun_prop
    · refine (h.2.2.1.abs.mul_const (π/2)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Function.uncurry,Real.norm_of_nonneg (cosKernel_nonneg _ _),
        (cosKernel_int x).2,id]
  have he : realLoss μ = fun t ↦ ∫ x, cosKernel x t ∂μ := funext fun _ ↦ (averaged_cos _).symm
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp only [(cosKernel_int _).2,integral_mul_const]
  rw [integral_congr_ae (show (fun x ↦ |x|) =ᵐ[μ] fun x ↦ x from
    h.2.1.mono fun _ hx ↦ abs_of_nonneg hx),h.2.2.2]

theorem convolution_power (h : LawAt μ a) (n : ℕ) :
    ∃ ν, LawAt ν (n*a) ∧ ∀ t, charFun ν t = charFun μ t ^ n := by
  have := h.1
  induction n with
  | zero =>
    refine ⟨Measure.dirac 0,⟨inferInstance,?_,integrable_dirac (by simp),?_⟩,?_⟩
    · simp
    · simp
    · intro t; simp [charFun_dirac]
  | succ n ih =>
    obtain ⟨ν,hν,he⟩ := ih
    have := hν.1
    refine ⟨ν ∗ μ,?_,fun t ↦ ?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]; exact hν.conv h
    · rw [charFun_conv,he,pow_succ]

end LogModulus

end MathPapers.OneSidedSmoothing
