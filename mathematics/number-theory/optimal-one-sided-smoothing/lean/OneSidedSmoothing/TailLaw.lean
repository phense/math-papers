module

public import OneSidedSmoothing.Smoothing

/-!
# Normalized survival laws for arbitrary nonnegative lengths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing


variable {μ : Measure ℝ} {d : ℝ}

theorem LawAt.surv_moment (h : LawAt μ d) (hi₂ : Integrable (fun x ↦ x^2) μ) :
    (∫ y, y * surv μ y) = (∫ x, x^2 ∂μ) / 2 := by
  have := h.1
  let G (x y : ℝ) := (Ioo 0 x).indicator (fun z ↦ z) y
  have he (x : ℝ) (hx : 0 ≤ x) : (∫ y, G x y) = x^2/2 := by
    unfold G
    rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx,integral_id]
    ring
  have hi : Integrable (Function.uncurry G) (μ.prod volume) := by
    have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    refine (integrable_prod_iff (measurable_snd.indicator hs).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun x ↦
        (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
          measurableSet_Ioo
    · refine (hi₂.div_const 2).congr ?_
      filter_upwards [h.2.1] with x hx
      have hn (y : ℝ) : 0 ≤ G x y := by
        by_cases h : y ∈ Ioo (0:ℝ) x
        · simpa only [G,indicator_of_mem h] using h.1.le
        · simp [G,indicator_of_notMem h]
      change x^2/2 = ∫ y, ‖G x y‖
      simp only [Real.norm_of_nonneg (hn _),he x hx]
  have hg (y : ℝ) : (∫ x, G x y ∂μ) = y * surv μ y := by
    by_cases h : 0 < y
    · have h' : (fun x ↦ G x y) = (Ioi y).indicator (fun _ ↦ y) := by
        funext x; simp [G,indicator,h]
      rw [h',integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,surv,
        indicator_of_mem (mem_Ioi.mpr h),mul_comm]
    · simp [G,indicator,h,surv_nonpos _ (not_lt.mp h)]
  have hh := integral_integral_swap hi
  rw [integral_congr_ae (show (fun x ↦ ∫ y, G x y) =ᵐ[μ] fun x ↦ x^2/2 from
    h.2.1.mono fun x hx ↦ he x hx),integral_div] at hh
  simp only [hg] at hh
  exact hh.symm

def mixUniform (μ : Measure ℝ) (d : ℝ) := law fun x ↦ surv μ x/d

theorem LawAt.mix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : LawAt μ d) (hd : 0 < d) (g : ℝ → E) :
    (∫ x, g x ∂mixUniform μ d) = ∫ x, (surv μ x/d) • g x := by
  rw [mixUniform,law,integral_withDensity_eq_integral_toReal_smul₀
    (h.surv_integrable.div_const d).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (surv_nonneg μ _) hd.le)]

theorem LawAt.second_lower (h : LawAt μ d) (hi₂ : Integrable (fun x ↦ x^2) μ) :
    d^2 ≤ ∫ x, x^2 ∂μ := by
  have := h.1
  have he : 0 ≤ ∫ x, x^2 - 2*d*x + d^2 ∂μ :=
    integral_nonneg (fun x ↦ by change 0 ≤ x^2-2*d*x+d^2; nlinarith [sq_nonneg (x-d)])
  have h₁ : Integrable (fun x ↦ 2*d*x) μ := h.2.2.1.const_mul _
  have hu : Integrable (fun x ↦ x^2-2*d*x) μ := hi₂.sub h₁
  rw [integral_add hu (integrable_const _),integral_sub hi₂ h₁,
    integral_const_mul,h.2.2.2,integral_const,probReal_univ,one_smul] at he
  linarith

theorem LawAt.mix_law (h : LawAt μ d) (hd : 0 < d)
    (hi₂ : Integrable (fun x ↦ x^2) μ) :
    LawAt (mixUniform μ d) ((∫ x, x^2 ∂μ)/(2*d)) := by
  have hi := h.surv_integrable.div_const d
  have he : (∫ x, x ∂mixUniform μ d) = (∫ x, x^2 ∂μ)/(2*d) := by
    rw [h.mix_integral hd,← div_div,← h.surv_moment hi₂,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    ring
  refine ⟨⟨?_⟩,?_,?_,he⟩
  · rw [mixUniform,law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x ↦ div_nonneg (surv_nonneg μ x) hd.le),
      integral_div,h.surv_integral,div_self hd.ne',ENNReal.ofReal_one]
  · rw [mixUniform,law,ae_withDensity_iff' hi.aemeasurable.ennreal_ofReal]
    exact ae_of_all _ fun x hx ↦ by
      by_contra! hh
      simp [surv_nonpos μ hh.le] at hx
  · apply Integrable.of_integral_ne_zero
    change (∫ x, x ∂mixUniform μ d) ≠ 0
    rw [he]
    have := lt_of_lt_of_le (pow_pos hd 2) (h.second_lower hi₂)
    positivity

theorem LawAt.mix_transform (h : LawAt μ d) (hd : 0 < d) (t : ℝ) :
    ((d*t:ℝ):ℂ) * charFun (mixUniform μ d) t = Complex.I * (1-charFun μ t) := by
  have hh : hat (surv μ) t = (d:ℂ) * charFun (mixUniform μ d) t := by
    rw [hat,charFun_apply_real,h.mix_integral hd,← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    rw [Complex.real_smul,wave]
    have hx : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  have ht := h.char_surv t
  rw [hh] at ht
  rw [Complex.ofReal_mul]
  linear_combination -Complex.I * ht + (d:ℂ)*t*charFun (mixUniform μ d) t * Complex.I_sq

theorem LawAt.mix_modulus (h : LawAt μ d) (hd : 0 < d) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun (mixUniform μ d) t‖ / |t| = ‖1-charFun μ t‖ / (d*t^2) := by
  have he := congrArg norm (h.mix_transform hd t)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hd,norm_mul,
    Complex.norm_I,one_mul] at he
  rw [← he,← sq_abs t]
  have ht' := abs_pos.mpr ht
  field_simp

theorem LawAt.mix_finite (h : LawAt μ d) (hd : 0 < d)
    (hi₂ : Integrable (fun x ↦ x^2) μ) : FiniteCost (mixUniform μ d) := by
  have hl := h.mix_law hd hi₂
  have := hl.1
  have := h.1
  rw [hl.finite_iff]
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    zero_lt_one).const_mul (2/d)).mono'
    (continuous_charFun.measurable.norm.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
  have he := h.mix_modulus hd ht'.ne'
  rw [abs_of_pos ht'] at he
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht'.le),he,
    Real.rpow_neg ht'.le,Real.rpow_two,← div_eq_mul_inv,div_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
    rw [norm_one]; linarith [norm_charFun_le_one (μ := μ) t])) (by positivity)

end MathPapers.OneSidedSmoothing
