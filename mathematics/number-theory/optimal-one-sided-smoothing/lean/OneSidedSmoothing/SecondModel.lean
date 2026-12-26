module

public import OneSidedSmoothing.SmoothTransfer

/-!
# The width correction for arbitrary laws in the spectral model
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b u ε : ℝ} {μ : Measure ℝ}

theorem secondMain_le (hu : 0 < u) : secondMain u ≤ sharpMain u :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

theorem main_margin (C : ℝ) :
    ∀ᶠ u in atTop, sharpMain u + 1 ≤ u^2 ∧
      ∀ y, u*(y-secondMain u) ≤ C → y ≤ sharpMain u + 1 := by
  obtain ⟨p,hp⟩ := exists_best
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    center_plus_u p] with u hu h hc
  rw [← sharpMain_eq hp] at hc
  have hu' := zero_lt_one.trans_le hu
  refine ⟨by linarith only [hu,hc],fun y hy ↦ ?_⟩
  apply le_of_mul_le_mul_left _ hu'
  linarith only [h,hy,mul_le_mul_of_nonneg_left (secondMain_le hu') hu'.le]

theorem far_lower (C : ℝ) :
    ∀ᶠ u in atTop, ∀ y, sharpMain u + 1 ≤ y → C ≤ u*(y-secondMain u) := by
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (0:ℝ)] with u h hu
  intro y hy
  exact h.trans (le_mul_of_one_le_right hu.le (by linarith only [hy,secondMain_le hu]))

theorem model_second_lower (hp : Best p) (h : ShapeLower p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {μ : Measure ℝ} {a : ℝ},
      LawAt μ a → Summable (fee (amplitude μ) (scale u)) →
      4*b-ε ≤ u*(budget u (scale u) a μ - secondMain u) := by
  filter_upwards [model_near_lower hp h hε,far_lower (4*b-ε)] with u hn hf
  intro μ a hμ hs
  rcases le_total (budget u (scale u) a μ) (sharpMain u + 1) with hc|hc
  · have hh := hn hμ hs hc
    exact le_trans (sub_le_sub_right (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) _) hh
  · exact hf _ hc

theorem model_second_upper (hp : Best p) (h : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∃ μ : Measure ℝ, LawAt μ (tuned u) ∧
      (∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 8) ∧ Summable (fee (amplitude μ) (scale u)) ∧
      u*(budget u (scale u) (tuned u) μ - secondMain u) ≤ 4*b+ε := by
  obtain ⟨M,hM⟩ := continuous_upper hp h (half_pos hε)
  have he := precision_allowance M 0
  simp only [pow_zero,mul_one] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),hM,scale_le_one,
    he.eventually (gt_mem_nhds (half_pos hε))] with u hu hh ht hl
  obtain ⟨μ,hμ,hc,hf,hb⟩ := hh
  obtain ⟨hi,hj⟩ := hf.expansion hμ (scale_pos hu) ht.le
  refine ⟨μ,hμ,hc,hi,?_⟩
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hj).2 hu.le,hb,hl]

end Prime

end MathPapers.OneSidedSmoothing
