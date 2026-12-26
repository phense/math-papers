module

public import OneSidedSmoothing.Height
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A positive continuous representative for the auxiliary density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p v : ℝ → ℝ} {r : ℝ}

theorem Window.law_stretch (hp : Window p) (hr : 0 < r) :
    law (stretch r p) = dilate r (law p) := by
  ext s hs
  have hm : Measurable (fun x : ℝ ↦ r*x) := by fun_prop
  have hn (x : ℝ) : 0 ≤ stretch r p x := mul_nonneg (inv_pos.mpr hr).le (hp.nn _)
  rw [dilate, Measure.map_apply hm hs,law,law,withDensity_apply _ hs,
    withDensity_apply _ (hm hs), ← ofReal_integral_eq_lintegral_ofReal
      (hp.toBoth.stretch hr).l1.integrableOn (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal hp.l1.integrableOn (ae_of_all _ hp.nn),
    ← integral_indicator hs, ← integral_indicator (hm hs)]
  congr 1
  rw [← stretch_mass hr (((fun x ↦ r*x) ⁻¹' s).indicator p)]
  congr 1
  ext x
  have hh : r⁻¹*x ∈ (fun y ↦ r*y) ⁻¹' s ↔ x ∈ s := by
    change r*(r⁻¹*x) ∈ s ↔ _
    rw [mul_inv_cancel_left₀ hr.ne']
  by_cases h : x ∈ s
  · rw [indicator_of_mem h,stretch,stretch,indicator_of_mem (hh.mpr h)]
  · rw [indicator_of_notMem h,stretch,indicator_of_notMem (mt hh.mp h),mul_zero]

structure PositiveProfile (p v : ℝ → ℝ) : Prop where
  win : Window p
  continuous : Continuous v
  pos : ∀ x ≥ 0, 0 < v x

/-- The extension is C¹ on the line. The probability law uses only
its restriction to the closed support interval. -/
def primitiveDensity (p v : ℝ → ℝ) (r x : ℝ) :=
  r⁻¹ * ((∫ t in r⁻¹*x..1, v t) / first p)

theorem PositiveProfile.primitive
    (rep : p =ᵐ[volume] (Ioo (0:ℝ) 1).indicator v) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in x..1, v t) = ∫ y in Ioi x, p y := by
  rw [intervalIntegral.integral_of_le hx.2,integral_Ioc_eq_integral_Ioo,← integral_indicator
    measurableSet_Ioo,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [rep] with y hy
  by_cases h : x < y
  · rw [indicator_of_mem (mem_Ioi.mpr h),hy]
    have h' := hx.1.trans_lt h
    simp [Set.indicator,h,h']
  · simp [Set.indicator,h]

theorem PositiveProfile.shape_edges (hp : PositiveProfile p v)
    (rep : p =ᵐ[volume] (Ioo (0:ℝ) 1).indicator v) (hr : 0 < r) :
    primitiveDensity p v r 0 = r⁻¹ / first p ∧ primitiveDensity p v r r = 0 := by
  have hh := hp.win.mass_split (x := 0) le_rfl
  simp only [intervalIntegral.integral_same,zero_add] at hh
  simp only [primitiveDensity, mul_zero, PositiveProfile.primitive rep (left_mem_Icc.mpr zero_le_one),hh,
    inv_mul_cancel₀ hr.ne',intervalIntegral.integral_same, zero_div,mul_zero,
    ← mul_div_assoc, mul_one,and_self]

theorem PositiveProfile.shape_derivative (hp : PositiveProfile p v) (r x : ℝ) :
    HasDerivAt (primitiveDensity p v r) (r⁻¹ * (-v (r⁻¹*x) * r⁻¹ / first p)) x := by
  have hc := hp.continuous
  have hf := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable (r⁻¹*x) 1) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hg : HasDerivAt (fun y ↦ r⁻¹*y) r⁻¹ x := by
    simpa using (hasDerivAt_id' x).const_mul r⁻¹
  exact ((hf.comp x hg).div_const _).const_mul _

theorem PositiveProfile.shape_C1 (hp : PositiveProfile p v) (r : ℝ) :
    ContDiff ℝ 1 (primitiveDensity p v r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hp.shape_derivative r x).differentiableAt,?_⟩
  rw [show deriv (primitiveDensity p v r) =
    (fun x ↦ r⁻¹ * (-v (r⁻¹*x) * r⁻¹ / first p))
    from funext (fun x ↦ (hp.shape_derivative r x).deriv)]
  have hc := hp.continuous
  fun_prop

theorem PositiveProfile.shape_slope_neg (hp : PositiveProfile p v) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    deriv (primitiveDensity p v r) x < 0 := by
  rw [(hp.shape_derivative r x).deriv]
  have hl : 0 < v (r⁻¹*x) := hp.pos _ (mul_nonneg (inv_pos.mpr hr).le hx)
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (inv_pos.mpr hr)) hp.win.first_pos)

theorem PositiveProfile.shape_strict (hp : PositiveProfile p v) (hr : 0 < r) :
    StrictAntiOn (primitiveDensity p v r) (Icc 0 r) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hp.shape_C1 r).continuous.continuousOn
    (fun x hx ↦ ?_)
  exact hp.shape_slope_neg hr (interior_subset hx).1

theorem PositiveProfile.shape_density (hp : PositiveProfile p v)
    (rep : p =ᵐ[volume] (Ioo (0:ℝ) 1).indicator v) (hr : 0 < r) :
    dilate r (law (smooth p)) = law ((Ioo 0 r).indicator (primitiveDensity p v r)) := by
  rw [← hp.win.smooth_window.law_stretch hr]
  congr 1
  ext x
  by_cases h : x ∈ Ioo (0 : ℝ) r
  · have h' : r⁻¹*x ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos (inv_pos.mpr hr) h.1,(inv_mul_lt_iff₀ hr).mpr (by simpa using h.2)⟩
    rw [indicator_of_mem h,stretch,smooth,primitiveDensity,PositiveProfile.primitive rep (Ioo_subset_Icc_self h'),
      hp.win.survival_formula _ h'.1]
  · rw [indicator_of_notMem h,hp.win.smooth_window.stretch_off hr h]

end MathPapers.OneSidedSmoothing
