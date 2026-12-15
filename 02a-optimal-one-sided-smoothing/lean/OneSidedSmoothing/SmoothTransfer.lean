module

public import OneSidedSmoothing.ContinuousCost
public import OneSidedSmoothing.ModelStability

/-!
# Uniform smoothing at inverse logarithmic precision
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b u ε : ℝ} {μ : Measure ℝ}

theorem smooth_width (hp : Best p) :
    ∀ᶠ u in atTop, ∀ {μ : Measure ℝ} {a : ℝ},
      LawAt μ a → Summable (fee (amplitude μ) (scale u)) →
      budget u (scale u) a μ ≤ sharpMain u + 1 → a+1/u^4 ∈ Icc (1/2:ℝ) 2 := by
  filter_upwards [eventually_ge_atTop (576:ℝ),center_plus_u p,model_coercive hp zero_lt_one]
    with u hu hc hl
  intro μ a hμ hs hcost
  rw [sharpMain_eq hp] at hcost
  have hu' : 0 < u := by linarith
  have ha : a ≤ u := by
    apply le_of_mul_le_mul_left _ hu'
    unfold budget at hcost
    linarith only [hcost,spectral_nonneg μ (scale u),hc,hu]
  obtain ⟨ν,hν,hf,_,hh⟩ := hl hμ hs ha
  have hd : penalty ν (a+1/u^4) ≤ (1/6)^2 := by
    apply le_of_mul_le_mul_left _ hu'
    linarith only [hcost,hh,hu]
  have ha' := add_pos_of_nonneg_of_pos (mean_nonneg hμ) (by positivity : 0 < 1/u^4)
  have he := abs_le.mp (penalty_bounds hν ha' hf hd (by norm_num) (by norm_num)).1
  constructor <;> linarith only [he.1,he.2]

theorem mollifier_cost (hε : 0 < ε) :
    ∀ᶠ u in atTop, u*(u*(1/u^4) + allowance (4*u^4) (scale u)) ≤ ε := by
  have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add (precision_allowance 4 4)
  norm_num at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℝ)] with u h hu
  refine le_trans (le_of_eq ?_) h.le
  field_simp

theorem smooth_transfer (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {μ : Measure ℝ} {a : ℝ},
      LawAt μ a → Summable (fee (amplitude μ) (scale u)) →
      a+1/u^4 ≤ 2 →
      ∃ ν, LawAt ν (a+1/u^4) ∧ FiniteCost ν ∧ IntegrableOn (logKernel ν) (Ioi 0) ∧
        tailDistance ν μ = 1/u^4 ∧
        u*(u*(a+1/u^4) + mainSum ν (scale u) - budget u (scale u) a μ) ≤ ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),scale_le_one,mollifier_cost hε] with u hu ht he
  intro μ a hμ hs ha
  have hu' := zero_lt_one.trans_le hu
  have h₄ : 1 ≤ u^4 := one_le_pow₀ hu
  have hd : 2/(1/u^4) ≤ 4*u^4 := by rw [one_div, div_inv_eq_mul]; linarith
  obtain ⟨ν,hν,hf,ho,hle⟩ := mollify hμ (by positivity : 0 < 1/u^4)
    (by linarith : 1 ≤ 4*u^4) (by linarith) hd
  have := hν.1
  refine ⟨ν,hν,hf.finite hν,hf.log_integrable,by
    rw [ordered_distance hμ hν ho,add_sub_cancel_left],?_⟩
  obtain ⟨hi,hj⟩ := hf.expansion hν (scale_pos hu') ht.le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hu'.le) he
  unfold budget
  linarith only [(abs_le.mp hj).1,spectral_mono hi hs hle]

theorem model_near_lower (hp : Best p) (h : ShapeLower p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {μ : Measure ℝ} {a : ℝ},
      LawAt μ a → Summable (fee (amplitude μ) (scale u)) →
      budget u (scale u) a μ ≤ sharpMain u + 1 →
      4*b + u^2*(√(a+1/u^4)-√(tuned u))^2 - ε ≤
        u*(budget u (scale u) a μ - secondMain u) := by
  filter_upwards [smooth_width hp,smooth_transfer (half_pos hε),
    continuous_lower hp h (half_pos hε)] with u h₀ h₁ h₂
  intro μ a hμ hs hcost
  have ha := h₀ hμ hs hcost
  obtain ⟨ν,hν,hf,hk,_,hh⟩ := h₁ hμ hs ha.2
  linarith only [h₂ ha hν hf hk,hh]

end Prime

end MathPapers.OneSidedSmoothing
