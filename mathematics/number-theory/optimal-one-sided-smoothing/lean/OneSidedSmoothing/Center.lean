module

public import OneSidedSmoothing.Scale

/-!
# The optimal constant term for the normalized pole and spectral sum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a u ε : ℝ} {μ : Measure ℝ}

/-- The entire expansion down to the constant term in the normalization
2π times the sum of absolute contributions divided by √x. -/
def center (p : ℝ → ℝ) (u : ℝ) :=
  (Z u)^2 + u + 2*seriesValue*Z u + 2*K (optimizer p 1) + spectralConstant

theorem center_eq (p : ℝ → ℝ) (hu : 0 < u) :
    center p u = baseline u (scale u) + 2*K (optimizer p 1) := by
  rw [center,baseline,log_scale hu]
  ring

theorem center_linear (p : ℝ → ℝ) :
    Tendsto (fun u ↦ (center p u - u^2/4 + u*log u)/u) atTop (𝓝 (1+seriesValue)) := by
  have hc := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
    (2*K (optimizer p 1)+spectralConstant)
  have he := (((log_ratio 2).add_const 1).add
    (relative_Z.const_mul (2*seriesValue))).add hc
  rw [mul_zero,add_zero,zero_add,show 2*seriesValue*(1/2) = seriesValue by ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp only [Pi.add_apply,center,Z]
  field_simp
  ring

theorem center_quadratic (p : ℝ → ℝ) :
    Tendsto (fun u ↦ center p u/u^2) atTop (𝓝 (1/4)) := by
  have h := (((center_linear p).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).sub
    (log_ratio 1)).add_const (1/4)
  rw [mul_zero,sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  field_simp
  ring

/-- The lower estimate retains a uniform quadratic penalty, including the
width. It applies to a stochastically larger law at a fixed distance. -/
theorem model_coercive (hp : Best p) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {μ : Measure ℝ} {a : ℝ}, LawAt μ a →
      Summable (fee (amplitude μ) (scale u)) → a ≤ u →
      ∃ ν, LawAt ν (a+1/u^4) ∧ FiniteCost ν ∧ tailDistance ν μ = 1/u^4 ∧
        center p u + u/8 * penalty ν (a+1/u^4) - ε ≤ budget u (scale u) a μ := by
  have he := loss_limit.eventually (gt_mem_nhds (half_pos hε))
  have hk := (Z_limit.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
    (penalty_absorbs hp (half_pos hε))
  have hj := relative_Z.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))
  filter_upwards [eventually_ge_atTop (1 : ℝ),scale_le_one,he,hk,hj]
    with u hu hs hl ht hj'
  intro μ a hμ hsum ha
  have hu' := zero_lt_one.trans_le hu
  have hb : 0 < 1/u^4 := by positivity
  have hu4 : u ≤ u^4 := le_self_pow₀ hu (by decide)
  have h1 := hu.trans hu4
  have h2 := one_div_le_one_div_of_le zero_lt_one h1
  rw [div_one] at h2
  have h3 : 2/(1/u^4) ≤ 4*u^4 := by rw [one_div, div_inv_eq_mul]; linarith
  have hz : 2*(-log (scale u)) ≤ u := by rw [log_scale hu',neg_neg,Z]; linarith [log_nonneg hu]
  obtain ⟨ν,hν,hf,ho,_,hlow⟩ := budget_lower hμ hsum (scale_pos hu') hs hz hb
    (by linarith : 1 ≤ 4*u^4) (by linarith) h3
  rw [log_scale hu',neg_neg] at hlow
  have ha' := add_pos_of_nonneg_of_pos (mean_nonneg hμ) hb
  have ht' := ht hν ha' hf
  have hz' : u/8 ≤ Z u/2 := by linarith [(lt_div_iff₀ hu').mp hj']
  refine ⟨ν,hν,hf.finite hν,by rw [ordered_distance hμ hν ho,add_sub_cancel_left],?_⟩
  rw [center_eq p hu']
  linarith only [ht',hlow,hl,mul_le_mul_of_nonneg_right hz'
    (penalty_nonneg hν ha' (hf.finite hν))]

end Prime

end MathPapers.OneSidedSmoothing
