module

public import OneSidedSmoothing.Dilation

/-!
# Exact conversion of averaged Mellin powers on the critical line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Complex (ZetaZeroIdx zetaZeroVal)

/-- The scaled term for one zero after averaging the dilation r. -/
def mellinFee (ν : Measure ℝ) (i : ZetaZeroIdx) :=
  (2*π/‖zetaZeroVal i‖) * ‖∫ r, (r : ℂ) ^ zetaZeroVal i ∂ν‖

def width (u : ℝ) := scale u / (2*π)

def poleFactor (u : ℝ) := 2*π * exp (u/2)

def primeCost (u : ℝ) (ν : Measure ℝ) :=
  poleFactor u * displacement ν + ∑' i, mellinFee ν i

variable {ν : Measure ℝ} {d r s u : ℝ} {z : ℂ}

theorem poleFactor_pos (u : ℝ) : 0 < poleFactor u := by unfold poleFactor; positivity

theorem width_pos (hu : 0 < u) : 0 < width u :=
  div_pos (scale_pos hu) (by positivity)

theorem width_eq (u : ℝ) : poleFactor u * width u = u := by
  rw [poleFactor,width,scale,exp_neg]
  field_simp

theorem critical_power (hr : 0 < r) (hz : z.re = 1/2) :
    (r : ℂ)^z = √r • wave z.im (log r) := by
  have he : √r = exp (log r/2) := by rw [Real.exp_half,exp_log hr]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le,
    wave,he,Complex.real_smul,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  have hh := Complex.re_add_im z
  rw [hz] at hh
  push_cast at hh ⊢
  linear_combination -(log r : ℂ) * hh

theorem amplitude_abs (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    amplitude μ |t| = amplitude μ t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (not_le.mp ht),amplitude,amplitude,charFun_neg,Complex.norm_conj]

theorem Dilation.mellin (h : Dilation s ν) (hs : Side s) (hd : 0 < d)
    (hz : z.re = 1/2) :
    Integrable (fun r : ℝ ↦ (r : ℂ)^z) ν ∧
    ‖∫ r, (r : ℂ)^z ∂ν‖ = average ν Real.sqrt * amplitude (logLaw ν d) (d*|z.im|) := by
  have := h.prob
  have := (h.pole_bound hd).1.1
  let t := d*s*z.im
  have he : (fun r ↦ √r • wave t (coord d r)) =ᵐ[ν] (fun r : ℝ ↦ (r : ℂ)^z) := by
    filter_upwards [h.pos,h.side] with r hr hside
    rw [critical_power hr hz]
    have ht : t * coord d r = z.im * log r := by
      rw [coord,show t * (|log r| / d) = z.im * (s * |log r|) by unfold t; field_simp,
        hs.log_eq hr hside]
    rw [wave,wave,← Complex.ofReal_mul,← Complex.ofReal_mul,ht]
  constructor
  · refine (h.root.int.mono' ?_ ?_).congr he
    · have hm := coord_measurable d
      unfold wave
      fun_prop
    · exact ae_of_all _ fun r ↦ by
        rw [norm_smul,wave_norm,mul_one,Real.norm_of_nonneg (sqrt_nonneg r)]
  · have ht : d * |z.im| = |t| := by
      simp only [t,abs_mul,abs_of_pos hd,hs.abs,mul_one]
    rw [ht,amplitude_abs,amplitude,logLaw,show charFun (tilt ν Real.sqrt (coord d)) t =
      ∫ x, wave t x ∂tilt ν Real.sqrt (coord d) from charFun_apply_real _,
      h.root.integral (coord_measurable d) (show Measurable (wave t) by unfold wave; fun_prop),
      integral_congr_ae he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.root.avg.le),
      mul_inv_cancel_left₀ h.root.avg.ne']

theorem Dilation.fees (h : Dilation s ν) (hs : Side s) (hu : 0 < u)
    (hRH : RiemannHypothesis) :
    mellinFee ν = fun i ↦ average ν Real.sqrt *
      fee (amplitude (logLaw ν (width u))) (scale u) i := by
  funext i
  rw [mellinFee, (h.mellin hs (width_pos hu) (Complex.zetaZeroVal_re_eq_half_of_rh hRH i)).2,
    fee,show width u * |(zetaZeroVal i).im| = scale u * (|(zetaZeroVal i).im| / (2*π)) by unfold width; ring]
  ring

theorem Dilation.cost (h : Dilation s ν) (hs : Side s) (hu : 0 < u)
    (hRH : RiemannHypothesis) :
    (Summable (mellinFee ν) ↔ Summable (fee (amplitude (logLaw ν (width u))) (scale u))) ∧
    primeCost u ν = poleFactor u * displacement ν +
      average ν Real.sqrt * spectral (amplitude (logLaw ν (width u))) (scale u) := by
  have := h.prob
  unfold primeCost spectral
  rw [h.fees hs hu hRH, summable_mul_left_iff h.root.avg.ne',tsum_mul_left]
  exact ⟨Iff.rfl,rfl⟩

end Prime

end MathPapers.OneSidedSmoothing
