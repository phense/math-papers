module

public import OneSidedSmoothing.Edge

/-!
# Equality of the inward and outward boundary deficits to first order
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p : ℝ → ℝ} {r : ℝ}

theorem radial_flip (z w : ℂ) {c : ℝ}
    (hd : ‖w-z‖ ≤ c*‖1-z‖) :
    |radial z w - radial w z| ≤ c * radial w z := by
  have hh : |‖1-w‖-‖1-z‖| ≤ c*‖1-z‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rwa [show 1-w-(1-z) = -(w-z) by ring,norm_neg]
  rw [radial,radial,← phase_polarize,← phase_polarize,norm_sub_rev (phase w),
    ← sub_div, ← sub_mul, abs_div,abs_mul, abs_of_nonneg (sq_nonneg ‖phase z-phase w‖),
    abs_of_pos (by norm_num : (0 : ℝ) < 2),← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by norm_num)

def shrinkError (p : ℝ → ℝ) (r : ℝ) := ∫ x, |(stretch r⁻¹ p-p) x|

theorem Best.relative_shrink (hp : Best p) (hr : 1 < r) (t : ℝ) :
    ‖hat p (r⁻¹*t)-hat p t‖ ≤ (420*shrinkError p r) * ‖1-hat p t‖ := by
  have hs := inv_pos.mpr (zero_lt_one.trans hr)
  have hq := hp.1.shrink hs (inv_le_one_of_one_le₀ hr.le)
  rw [← hat_stretch hs, ← hat_sub hq.l1 hp.1.l1]
  have hn : 0 ≤ shrinkError p r := integral_nonneg (fun _ ↦ abs_nonneg _)
  rcases le_total |t| 2 with ht | ht
  · refine ((hq.difference hp.1).chord t).trans ?_
    change |t| * shrinkError p r ≤ _
    linarith [mul_le_mul_of_nonneg_left (hp.chord_small ht) hn]
  · refine (hat_bound _ t).trans ?_
    change shrinkError p r ≤ _
    linarith [mul_le_mul_of_nonneg_left (hp.chord_large ht) hn]

theorem Best.shrink_limit (hp : Best p) :
    Tendsto (shrinkError p) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ ↦ 4000000*((r-1)*action p)) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 4000000*((r-1)*action p)) := by fun_prop
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hh : ∀ᶠ r in 𝓝[>] (1 : ℝ), shrinkError p r ^ 2 ≤ 4000000*((r-1)*action p) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hs := inv_pos.mpr (zero_lt_one.trans (mem_Ioi.mp hr))
    have hq := hp.1.shrink hs (inv_le_one_of_one_le₀ (mem_Ioi.mp hr).le)
    refine (hq.difference hp.1).mass_le.trans ((hp.growth hq).trans ?_)
    rw [action_stretch hs,inv_inv]
    exact le_of_eq (by ring)
  have hx (r : ℝ) : 0 ≤ shrinkError p r := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hu := hl.sqrt
  rw [sqrt_zero] at hu
  exact squeeze_zero' (Eventually.of_forall hx)
    (hh.mono fun r hr ↦ le_sqrt_of_sq_le hr) hu

theorem Best.balanced_change (hp : Best p) (hr : 1 < r) :
    |radialCost p r⁻¹ - r * radialCost p r| ≤
      (420 * shrinkError p r) * (r * radialCost p r) := by
  have hr' := zero_lt_one.trans hr
  have hs := inv_pos.mpr hr'
  let F (t : ℝ) := radial (hat p t) (hat p (r⁻¹*t))
  let G (t : ℝ) := radial (hat p (r⁻¹*t)) (hat p t)
  have hi : Integrable F := hp.1.radial_integrable hs
  have hj : Integrable G := by
    have hh := (integrable_comp_mul_left_iff _ hs.ne').mpr (hp.1.radial_integrable hr')
    simpa only [G,mul_inv_cancel_left₀ hr'.ne'] using hh
  have he : (∫ t, G t) = r * radialCost p r := by
    simpa only [G, radialCost, mul_inv_cancel_left₀ hr'.ne', inv_inv,
      abs_of_pos hr', smul_eq_mul] using Measure.integral_comp_mul_left
      (fun t ↦ radial (hat p t) (hat p (r*t))) r⁻¹
  rw [← he, show radialCost p r⁻¹ = ∫ t, F t from rfl, ← integral_sub hi hj, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs (hj.const_mul _)
    (fun t ↦ radial_flip _ _ (hp.relative_shrink hr t)))

theorem Best.endpoint_square (hp : Best p) : π * traceProfile p 1 ^ 2 = 2 * action p := by
  let V (r : ℝ) := -action p + π * edgeAverage (traceProfile p) r
  let C := -action p + π * traceProfile p 1 ^ 2
  have hv : Tendsto V (𝓝[>] (1 : ℝ)) (𝓝 C) :=
    ((edge_limit hp.1.profile_continuous).const_mul π).const_add _
  have hx : ∀ᶠ r in 𝓝[>] (1 : ℝ),
      |action p - V r| ≤ (420*shrinkError p r) * V r := by
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hr : 1 < r := hr'
    have hh := div_le_div_of_nonneg_right (hp.balanced_change hr) (sub_pos.mpr hr).le
    rw [hp.inward hr] at hh
    unfold V
    rw [← hp.outward hr]
    rw [show |(r-1)*action p-r*radialCost p r| / (r-1) =
      |((r-1)*action p-r*radialCost p r)/(r-1)| by rw [abs_div,abs_of_pos (sub_pos.mpr hr)],
      sub_div, mul_div_cancel_left₀ _ (sub_pos.mpr hr).ne',
      mul_div_assoc (420*shrinkError p r)] at hh
    exact hh
  have hh := le_of_tendsto_of_tendsto ((hv.const_sub (action p)).abs)
    ((hp.shrink_limit.const_mul 420).mul hv) hx
  rw [mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hh
  unfold C at hh
  linarith

/-- Both traces are one-sided, without a continuity convention for
the zero extension of the optimizer at the endpoints. -/
theorem Best.endpoints (hp : Best p) :
    π * traceProfile p 0 = action p ∧ traceProfile p 1 ^ 2 = 2 * traceProfile p 0 ∧
    0 < traceProfile p 0 ∧ traceProfile p 0 ≤ 1 ∧ traceProfile p 0 < traceProfile p 1 := by
  have he : π * traceProfile p 0 = action p := by
    unfold traceProfile; linarith [hp.1.left_value]
  have hx : traceProfile p 1 ^ 2 = 2 * traceProfile p 0 := by
    apply mul_left_cancel₀ pi_pos.ne'
    linarith [hp.endpoint_square]
  have hu : traceProfile p 0 ≤ 1 := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith [hp.level_bound,mul_nonneg pi_pos.le (sq_nonneg (level p-1))]
  have hl (x : ℝ) (hx : 0 ≤ x) : 0 < traceProfile p x := by
    unfold traceProfile; linarith [hp.1.margin hx]
  have h0 := hl 0 le_rfl
  exact ⟨he,hx,h0,hu,by nlinarith [hl 1 zero_le_one,mul_le_of_le_one_left h0.le hu]⟩

end MathPapers.OneSidedSmoothing
