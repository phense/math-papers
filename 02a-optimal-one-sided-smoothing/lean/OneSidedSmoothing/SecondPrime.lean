module

public import OneSidedSmoothing.SecondModel
public import OneSidedSmoothing.PoleSlack

/-!
# Preserving inverse logarithmic precision through the change of law
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b s u ε : ℝ} {μ : Measure ℝ}

theorem prime_second_lower (rh : RiemannHypothesis)
    (hp : Best p) (h : ShapeLower p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {s : ℝ} {ν : Measure ℝ}, Side s → Dilation s ν →
      Summable (mellinFee ν) → 4*b-ε ≤ u*(primeCost u ν - secondMain u) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),main_margin 0,far_lower (4*b-ε),
    model_second_lower hp h (half_pos hε),pole_small zero_lt_one,
    (pole_limit 5).eventually (gt_mem_nhds (half_pos (half_pos hε)))]
    with u hu hm hf hl hs' he
  intro s ν hs hν hi
  by_cases hc : primeCost u ν ≤ u^2
  · have hh := (hν.small_pole hs hu rh hc hs'.1).2.1
    have hg := hl (hν.pole_bound (width_pos hu)).1 ((hν.cost hs hu rh).1.mp hi)
    rw [div_eq_mul_inv] at he hh
    linarith only [mul_le_mul_of_nonneg_left hh hu.le,hg,he]
  · exact hf _ (hm.1.trans (le_of_not_ge hc))

theorem prime_second_upper (rh : RiemannHypothesis)
    (hp : Best p) (h : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {s : ℝ}, Side s →
      ∃ ν : Measure ℝ, Dilation s ν ∧ Summable (mellinFee ν) ∧
        (∀ᵐ r ∂ν, r ∈ Icc (1/2:ℝ) 2) ∧
        u*(primeCost u ν - secondMain u) ≤ 4*b+ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),main_margin (4*b+ε/2),
    width_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    (exp_loss_power 3 8 (by norm_num)).eventually (gt_mem_nhds (half_pos hε)),
    model_second_upper hp h (half_pos hε)] with u hu hm hw he hl
  intro s hs
  obtain ⟨μ,hμ,hc,hi,hb⟩ := hl
  obtain ⟨hν,hsum,hh⟩ := hs.window_bound rh hu hμ hc hi
  refine ⟨_,hν,hsum,hs.bounded_unbias hu hw.le hc,?_⟩
  have h₀ : 0 ≤ exp (8*width u)-1 := sub_nonneg.mpr (one_le_exp
    (by have := width_pos hu;positivity))
  have hd := (hm.2 _ hb).trans hm.1
  linarith only [he,hb,mul_le_mul_of_nonneg_left hh hu.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hu.le h₀)]

end Prime

end MathPapers.OneSidedSmoothing
