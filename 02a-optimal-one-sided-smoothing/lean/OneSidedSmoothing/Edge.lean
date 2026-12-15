module

public import OneSidedSmoothing.Stretch

/-!
# The contribution from a moving endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- The average of the two opposite boundary profiles on the sliver. -/
def edgeAverage (g : ℝ → ℝ) (r : ℝ) :=
  (∫ x in Ico (1 : ℝ) r, g x * g (r⁻¹*x)) / (r-1)

theorem edge_limit {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (edgeAverage g) (𝓝[>] (1 : ℝ)) (𝓝 (g 1 ^ 2)) := by
  let F (z : ℝ × ℝ) := g z.2 * g (z.1⁻¹*z.2)
  have hc : ContinuousAt F (1,1) := by
    unfold F
    fun_prop (disch := norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1+δ by linarith)] with r hr
  have hr' := sub_pos.mpr hr.1
  have ha (x : ℝ) (hx : x ∈ Ico (1 : ℝ) r) :
      ‖g x * g (r⁻¹*x) - g 1^2‖ ≤ ε/2 := by
    have hh := hd (x := (r,x)) (by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      dsimp
      rw [abs_of_pos hr', abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact max_lt (by linarith [hr.2]) (by linarith [hx.2,hr.2]))
    simpa [F,dist_eq_norm,sq] using hh.le
  have hi : Continuous (fun x ↦ g x * g (r⁻¹*x)) := by fun_prop
  have hv : volume.real (Ico (1 : ℝ) r) = r-1 := by
    rw [Real.volume_real_Ico, max_eq_left hr'.le]
  have hb := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (by rw [Real.volume_Ico];finiteness) ha
  rw [integral_sub (hi.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (integrableOn_const (by rw [Real.volume_Ico];finiteness)),setIntegral_const,hv,
    smul_eq_mul,Real.norm_eq_abs] at hb
  rw [Real.dist_eq,edgeAverage,div_sub' hr'.ne',abs_div,abs_of_pos hr',div_lt_iff₀ hr']
  nlinarith

/-- This formula is continuous on the whole line and agrees with p in
the open unit interval. Outside, it gives twice the dual margin. -/
def traceProfile (p : ℝ → ℝ) (x : ℝ) := 2*(level p - rest p x)

variable {p : ℝ → ℝ} {r : ℝ}

theorem Window.profile_continuous (hp : Window p) : Continuous (traceProfile p) :=
  continuous_const.mul (continuous_const.sub hp.rest_continuous)

theorem Best.outward (hp : Best p) (hr : 1 < r) :
    r * radialCost p r / (r-1) = -action p + π * edgeAverage (traceProfile p) r := by
  have hr' := zero_lt_one.trans hr
  have hq : QuasiMeasurePreserving (fun x : ℝ ↦ r⁻¹*x) volume volume :=
    ⟨by fun_prop, by rw [Real.map_volume_mul_left (inv_ne_zero hr'.ne')]
                     exact Measure.smul_absolutelyContinuous⟩
  have he : (fun x ↦ (level p-potential p x)*stretch r p x) =ᵐ[volume]
      (fun x ↦ (r⁻¹/2)*((Ico (1 : ℝ) r).indicator
        (fun y ↦ traceProfile p y * traceProfile p (r⁻¹*y)) x)) := by
    filter_upwards [hp.contact, hq.ae hp.canonical] with x hx hx'
    by_cases h : x ∈ Ico (1 : ℝ) r
    · have h' : r⁻¹*x ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos (inv_pos.mpr hr') (zero_lt_one.trans_le h.1),
         (inv_mul_lt_iff₀ hr').mpr (by simpa using h.2)⟩
      rw [indicator_of_mem h,stretch,hx',indicator_of_mem h',potential,
        hp.1.off x (fun hl ↦ h.1.not_gt hl.2)]
      unfold traceProfile
      ring
    · rw [indicator_of_notMem h,mul_zero]
      by_cases h' : x ∈ Ioo (0 : ℝ) 1
      · rw [hx h',sub_self,zero_mul]
      · rw [hp.1.stretch_off hr' (fun hi ↦ h ⟨le_of_not_gt (fun hl ↦ h' ⟨hi.1,hl⟩),hi.2⟩),
          mul_zero]
  rw [hp.1.radial_eq hr',integral_congr_ae he,integral_const_mul,
    integral_indicator measurableSet_Ico,edgeAverage]
  have h0 := sub_pos.mpr hr
  field_simp
  ring

end MathPapers.OneSidedSmoothing
