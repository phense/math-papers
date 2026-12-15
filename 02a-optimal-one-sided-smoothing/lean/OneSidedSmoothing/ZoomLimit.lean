module

public import OneSidedSmoothing.RoundedPulse

/-!
# Fourier convergence with a dilation that fixes the dominating function
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {d t : ℝ}

def zoom (d : ℝ) := (shrink d)⁻¹

theorem small_cells : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioc (0:ℝ) (1/6) :=
  Ioc_mem_nhdsGT (by norm_num)

theorem zoom_bounds (hd : d ∈ Ioc (0:ℝ) (1/6)) : zoom d ∈ Icc (1:ℝ) 2 := by
  obtain ⟨hl,hh⟩ := shrink_bounds hd
  have hr : 0 < shrink d := by linarith
  exact ⟨(one_le_inv₀ hr).mpr hh,(inv_le_iff_one_le_mul₀ hr).mpr (by linarith)⟩

theorem zoom_tendsto : Tendsto zoom (𝓝[>] 0) (𝓝 1) := by
  have hz : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold zoom shrink
  simpa only [mul_zero,sub_zero,inv_one] using
    ((hz.const_mul 3).const_sub 1).inv₀ (by norm_num)

theorem zoom_mul (t : ℝ) : Tendsto (fun d ↦ zoom d*t) (𝓝[>] 0) (𝓝 t) := by
  simpa only [one_mul] using zoom_tendsto.mul_const t

theorem zoom_rounded (hv : Tangent v) (hd : d ∈ Ioc (0:ℝ) (1/6)) (t : ℝ) :
    hat (rounded v d) (zoom d*t) = (hat (cell d) (zoom d*t))^2 * hat v t := by
  have hr : 0 < shrink d := lt_of_lt_of_le (by norm_num) (shrink_bounds hd).1
  rw [rounded_hat hv hr,zoom,mul_inv_cancel_left₀ hr.ne']

theorem zoom_norm (hv : Tangent v) (hd : d ∈ Ioc (0:ℝ) (1/6)) (t : ℝ) :
    ‖hat (rounded v d) (zoom d*t)‖ ≤ ‖hat v t‖ := by
  rw [zoom_rounded hv hd,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (cell_norm hd.1 _))

theorem zoom_hat (hv : Tangent v) (t : ℝ) :
    Tendsto (fun d ↦ hat (rounded v d) (zoom d*t)) (𝓝[>] 0) (𝓝 (hat v t)) := by
  have hz : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun d ↦ hat (cell d) (zoom d*t)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (small_cells.mono fun d hd ↦ cell_chord hd.1 (zoom d*t)) ?_)
    simpa only [mul_zero] using (zoom_mul t).abs.mul hz
  have hi := (hh.pow 2).mul_const (hat v t)
  rw [one_pow,one_mul] at hi
  exact hi.congr' (small_cells.mono fun _ hd ↦ (zoom_rounded hv hd t).symm)

theorem zoom_fee (hp : Best p) (hv : Tangent v) (ht : 0 < t) :
    Tendsto (fun d ↦ changeFee p (rounded v d) (zoom d*t)) (𝓝[>] 0) (𝓝 (changeFee p v t)) := by
  have := hp.1.smooth_window.at_first.1
  have hc : Continuous (radius p) := continuous_charFun.norm
  have hn := radius_pos hp ht
  have hs := zoom_mul t
  have hr := hs.div ((hc.continuousAt.tendsto.comp hs).const_mul 2) (by positivity)
  have he := (continuousAt_phase (hp.1.hat_ne_one ht.ne')).tendsto.comp
    ((continuous_hat hp.1.l1).continuousAt.tendsto.comp hs)
  have hy := (continuous_star.continuousAt.tendsto.comp he).mul (zoom_hat hv t)
  exact (hr.mul ((Complex.continuous_im.continuousAt.tendsto.comp hy).pow 2)).add
    ((hs.log ht.ne').mul (Complex.continuous_re.continuousAt.tendsto.comp hy))

end Response

end MathPapers.OneSidedSmoothing
