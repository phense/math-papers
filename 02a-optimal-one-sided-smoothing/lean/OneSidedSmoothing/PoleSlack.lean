module

public import OneSidedSmoothing.ModelStability
public import OneSidedSmoothing.Candidate

/-!
# The width defect between logarithmic and physical shifts
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {ν : Measure ℝ} {u s ε : ℝ}

theorem Dilation.small_pole (h : Dilation s ν) (hs : Side s) (hu : 0 < u)
    (hRH : RiemannHypothesis) (hcost : primeCost u ν ≤ u^2) (hb : u^2/poleFactor u ≤ 1/2) :
    displacement ν ≤ u^2/poleFactor u ∧
    budget u (scale u) (logMean ν (width u)) (logLaw ν (width u))
      ≤ primeCost u ν + 2*(u^4/poleFactor u) ∧
    budget u (scale u) (logMean ν (width u)) (logLaw ν (width u)) +
      u*(displacement ν/width u - logMean ν (width u)) ≤
        primeCost u ν + 2*(u^4/poleFactor u) := by
  let L := budget u (scale u) (logMean ν (width u)) (logLaw ν (width u))
  have hd : displacement ν ≤ u^2/poleFactor u := by
    rw [le_div_iff₀ (poleFactor_pos u),mul_comm]
    exact (primeCost_pole ν u).trans hcost
  refine ⟨hd,?_⟩
  have ht := h.comparison hs hu hRH hcost
  have hh : L ≤ 2*u^2 := by
    linarith only [ht.2,hcost,mul_le_mul_of_nonneg_right hb ht.1]
  have hl : 0 ≤ u^2/poleFactor u := div_nonneg (sq_nonneg _) (poleFactor_pos u).le
  have he : u^2/poleFactor u*(2*u^2) = 2*(u^4/poleFactor u) := by ring
  constructor
  · linarith only [ht.2,he,mul_le_mul_of_nonneg_left hh hl]
  · have hm := (h.pole_bound (width_pos hu)).1
    have hg : spectral (amplitude (logLaw ν (width u))) (scale u) ≤ 2*u^2 :=
      le_trans (le_add_of_nonneg_left (mul_nonneg hu.le (mean_nonneg hm))) hh
    have ha : 1 - average ν Real.sqrt ≤ u^2/poleFactor u := by
      linarith only [(abs_le.mp h.loss).1,hd]
    have hn := mul_le_mul ha hg (spectral_nonneg _ _) hl
    have hw : u*(displacement ν/width u) = poleFactor u * displacement ν := by
      rw [← mul_div_assoc,div_eq_iff (width_pos hu).ne',mul_right_comm,width_eq]
    rw [(h.cost hs hu hRH).2,budget]
    linarith only [hn,he,hw]

theorem pole_small (hε : 0 < ε) :
    ∀ᶠ u in atTop, u^2/poleFactor u ≤ 1/2 ∧ u^2/poleFactor u ≤ 1/u ∧
      width u ≤ 1/u ∧ 0 < 1-8*width u ∧ 2*(u^4/poleFactor u) ≤ ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (pole_limit 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (pole_limit 3).eventually (gt_mem_nhds zero_lt_one),
    width_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    (pole_limit 4).eventually (gt_mem_nhds (half_pos hε))] with u hu h₂ h₃ hw h₄
  have hf := poleFactor_pos u
  refine ⟨h₂.le,?_,?_,by linarith only [hw],by linarith only [h₄]⟩
  · rw [le_div_iff₀ hu,← mul_div_right_comm,← pow_succ]
    exact h₃.le
  · have he : width u * u = u^2/poleFactor u := by
      rw [eq_div_iff hf.ne',mul_right_comm,mul_comm (width u),width_eq,sq]
    rw [le_div_iff₀ hu,he]
    linarith

end Prime

end MathPapers.OneSidedSmoothing
