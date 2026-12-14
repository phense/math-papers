module

public import VonKochPrimeError.ZeroWaves
public import VonKochPrimeError.SingleFinite

/-!
# The normalized gap of one fixed window

The first term is an absolutely convergent wave in logarithmic
time. The positive correction comes from prime cubes. The explicit
error is uniform in the period and the observation time.
-/

@[expose] public section
open Real Set Filter Chebyshev MeasureTheory
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def scaled (P t : ℝ) : ℝ := exp (t/2) * (P - sample P t)

def shape (t u : ℝ) : ℝ := exp (u/2) * (4/3 + 2*(wave (t-u)).re)

def profile (P t : ℝ) : ℝ := ∫ u in (0:ℝ)..P, shape t u

def cube (P : ℝ) : ℝ := 9/4 * (exp (2/3*P) - 1)

lemma scaled_log {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    scaled (log q) (log x) = √x * (log q - primeSum q x) := by
  rw [scaled,sample_log hq hx,exp_half,exp_log hx]

lemma cube_pos {P : ℝ} (hp : 0 < P) : 0 < cube P :=
  mul_pos (by norm_num) (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))

lemma rate_continuous : Continuous (accumulate rate) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let f (u : ℝ) := ∑ p ∈ ⌊exp (t+1)⌋₊.primesLE, weight p * rate (u-log p)
  have hc : Continuous f := by unfold f rate; fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show t < t+1 by linarith)] with u hu
  exact (accumulate_eq (fun _ => rate_zero) hu.le).symm

lemma shape_continuous (t : ℝ) : Continuous (shape t) := by
  have hc : Continuous (fun u => (wave (t-u)).re) :=
    Complex.continuous_re.comp (wave_continuous.comp (continuous_const.sub continuous_id))
  exact Continuous.mul (by fun_prop) (continuous_const.add (continuous_const.mul hc))

def density (t u : ℝ) : ℝ := exp (t/2) * (1 - accumulate rate (t-u))

lemma density_continuous (t : ℝ) : Continuous (density t) :=
  continuous_const.mul (continuous_const.sub
    (rate_continuous.comp (continuous_const.sub continuous_id)))

theorem scaled_integral (P t : ℝ) :
    scaled P t = ∫ u in (0:ℝ)..P, density t u := by
  let f (u : ℝ) := exp (t/2) * (residual t - residual (t-u))
  have hd (u : ℝ) : HasDerivAt f (density t u) u := by
    have hu := (residual_deriv (t-u)).comp u ((hasDerivAt_id' u).const_sub t)
    simpa only [f,density,Function.comp_def,sub_zero,mul_neg_one,neg_neg] using
      (hu.const_sub (residual t)).const_mul (exp (t/2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((density_continuous t).intervalIntegrable _ _)]
  simp [f,scaled,residual_sub,sample]

lemma exponential_area (P a : ℝ) (ha : 0 < a) :
    (∫ u in (0:ℝ)..P, exp (a*u)) = (exp (a*P)-1)/a := by
  have hd (u : ℝ) : HasDerivAt (fun v => exp (a*v)/a) (exp (a*u)) u := by
    refine ((((hasDerivAt_id' u).const_mul a).exp).div_const a).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u => exp (a*u))).intervalIntegrable _ _)]
  rw [mul_zero,exp_zero,sub_div]

private lemma shift_exp (a t u : ℝ) :
    exp (t/2) * exp (-a*(t-u)) = exp ((1/2-a)*t) * exp (a*u) := by
  rw [← exp_add,← exp_add]
  ring_nf

lemma leading_shift (t u : ℝ) :
    exp (t/2) * leading (t-u) = shape t u + (3/2*exp (-(1/6)*t)) * exp (2/3*u) := by
  rw [leading,shape,mul_add,← mul_assoc,shift_exp,mul_left_comm (exp (t/2)) (3/2),
    shift_exp,sub_self,zero_mul,exp_zero,one_mul,show (1:ℝ)/2-2/3 = -(1/6) by ring]
  ring_nf

/-- The factor on the right depends only on the lower endpoint
t-P. In particular the estimate still applies to varying periods. -/
theorem gap_expansion (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ P t : ℝ, 0 ≤ P → 2 ≤ exp (t-P) →
      |scaled P t - profile P t - cube P * exp (-(1/6)*t)| ≤
        B * exp (-(1/30)*(t-P)) * (cube P * exp (-(1/6)*t)) := by
  obtain ⟨B,hB,h⟩ := derivative_expansion rh
  refine ⟨B*2/3,by positivity,fun P t hp ht => ?_⟩
  let C := B*2/3 * exp (-(1/30)*(t-P))
  let J (u : ℝ) := (3/2*exp (-(1/6)*t)) * exp (2/3*u)
  have hc : Continuous J := by unfold J; fun_prop
  have hj : (∫ u in (0:ℝ)..P, J u) = cube P * exp (-(1/6)*t) := by
    unfold J cube
    rw [intervalIntegral.integral_const_mul,exponential_area P (2/3) (by norm_num)]
    ring
  have hb (u : ℝ) (hu : u ∈ Icc (0:ℝ) P) :
      |density t u - shape t u - J u| ≤ C * J u := by
    have hh := h (t-u) (ht.trans (exp_le_exp.mpr (by linarith [hu.2])))
    have he := mul_le_mul_of_nonneg_left hh (exp_pos (t/2)).le
    rw [← abs_of_pos (exp_pos (t/2)),← abs_mul,abs_of_pos (exp_pos (t/2)),
      mul_sub,leading_shift,← sub_sub,mul_left_comm (exp (t/2)) B] at he
    refine he.trans ?_
    have hf : exp (t/2) * exp (-(7/10)*(t-u)) =
        exp (-(1/30)*(t-u)) * exp (-(1/6)*t) * exp (2/3*u) := by
      rw [← exp_add,← exp_add,← exp_add]
      ring_nf
    rw [hf]
    refine le_trans (b := B*(exp (-(1/30)*(t-P))*exp (-(1/6)*t)*exp (2/3*u))) ?_ ?_
    · gcongr B * (exp ?_ * _ * _)
      linarith [hu.2]
    · unfold C J
      exact le_of_eq (by ring)
  rw [scaled_integral,profile,← hj,← intervalIntegral.integral_sub
      (density_continuous t |>.intervalIntegrable _ _)
      (shape_continuous t |>.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (((density_continuous t).intervalIntegrable _ _).sub
      ((shape_continuous t).intervalIntegrable _ _)) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs hp).trans
    (intervalIntegral.integral_mono_on hp
      ((((density_continuous t).intervalIntegrable _ _).sub
        ((shape_continuous t).intervalIntegrable _ _)).sub (hc.intervalIntegrable _ _)).abs
      ((continuous_const.mul hc).intervalIntegrable _ _) hb)

theorem gap_squeeze (rh : RiemannHypothesis) :
    ∃ T : ℝ, ∀ P t : ℝ, 0 < P → T ≤ t-P →
      0 < scaled P t - profile P t ∧
        scaled P t - profile P t ≤ 2*cube P * exp (-(1/6)*t) := by
  obtain ⟨B,hB,h⟩ := gap_expansion rh
  have ht : Tendsto (fun u : ℝ => exp (-(1/30)*u)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/30:ℝ) < 0))
  have hl := ht.const_mul B
  rw [mul_zero] at hl
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_exp_atTop.eventually
    (eventually_ge_atTop 2)).and (hl.eventually (gt_mem_nhds one_pos)))
  refine ⟨T,fun P t hp hs => ?_⟩
  have he := hT _ hs
  have hu := abs_le.mp (h P t hp.le he.1)
  have hc := mul_lt_of_lt_one_left (mul_pos (cube_pos hp) (exp_pos (-(1/6)*t))) he.2
  constructor <;> linarith

theorem profile_lt_scaled (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P) :
    ∀ᶠ t : ℝ in atTop, profile P t < scaled P t := by
  obtain ⟨T,hT⟩ := gap_squeeze rh
  filter_upwards [eventually_ge_atTop (T+P)] with t ht
  exact sub_pos.mp (hT P t hp (by linarith)).1

theorem gap_tends_zero (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P) :
    Tendsto (fun t => scaled P t - profile P t) atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := gap_squeeze rh
  have ht : Tendsto (fun t : ℝ => exp (-(1/6)*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/6:ℝ) < 0))
  have hl := ht.const_mul (2*cube P)
  rw [mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [eventually_ge_atTop (T+P)] with t hu
  have hh := hT P t hp (by linarith)
  rw [Real.norm_eq_abs,abs_of_pos hh.1]
  exact hh.2

theorem profile_bounds (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) (t : ℝ) :
    (8/3-4*Complex.ramanujanTau) * (exp (P/2)-1) ≤ profile P t ∧
    profile P t ≤ (8/3+4*Complex.ramanujanTau) * (exp (P/2)-1) := by
  have he (u : ℝ) := abs_le.mp ((Complex.abs_re_le_norm _).trans (wave_bound rh (t-u)))
  have hi (a : ℝ) : IntervalIntegrable (fun u => a * exp (1/2*u)) volume 0 P :=
    (by fun_prop : Continuous (fun u : ℝ => a * exp (1/2*u))).intervalIntegrable _ _
  have ht := (shape_continuous t).intervalIntegrable (μ := volume) 0 P
  have hl (u : ℝ) (_ : u ∈ Icc 0 P) :
      (4/3-2*Complex.ramanujanTau) * exp (1/2*u) ≤ shape t u := by
    rw [shape,show (1:ℝ)/2*u = u/2 by ring,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [(he u).1]) (exp_pos _).le
  have hu (u : ℝ) (_ : u ∈ Icc 0 P) :
      shape t u ≤ (4/3+2*Complex.ramanujanTau) * exp (1/2*u) := by
    rw [shape,show (1:ℝ)/2*u = u/2 by ring,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(he u).2]) (exp_pos _).le
  have h₁ := intervalIntegral.integral_mono_on hp (hi _) ht hl
  have h₂ := intervalIntegral.integral_mono_on hp ht (hi _) hu
  rw [intervalIntegral.integral_const_mul,exponential_area P (1/2) (by norm_num),
    show (1:ℝ)/2*P = P/2 by ring] at h₁ h₂
  unfold profile
  constructor <;> linarith

end
end MathPapers.VonKochPrimeError.Single
