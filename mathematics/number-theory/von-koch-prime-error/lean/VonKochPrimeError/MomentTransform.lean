module

public import VonKochPrimeError.MomentError
public import VonKochPrimeError.OneSided
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A dilation difference of prime moments detects zeros

In logarithmic time the normalized moment is the original prime
series applied to a decaying exponential with a jump at zero.
Subtracting the translate kills the pole at one. The resulting
multiplier is z(z+1)/2 times the multiplier of the smooth window.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- Value one at zero counts an endpoint prime. -/
def pulse (t : ℝ) : ℝ := if 0 ≤ t then exp (-2*t) else 0

def traceMoment (t : ℝ) : ℝ := moment (exp t) / (exp t)^2

lemma pulse_zero (t : ℝ) (ht : t < 0) : pulse t = 0 := ite_eq_right ht.not_ge

lemma pulse_measurable : Measurable pulse :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma pulse_bound (t : ℝ) : |pulse t| ≤ 1 := by
  rw [pulse]
  split_ifs with h
  · rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith
  · simp

theorem traceMoment_eq : traceMoment = accumulate pulse := by
  ext t
  rw [traceMoment,moment,Finset.sum_div,accumulate_eq_right pulse_zero (le_refl _)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hr.pos
  have ht := (log_le_iff_le_exp hp₀).mpr ((Nat.le_floor_iff (exp_pos _).le).mp hl)
  rw [weight,pulse,ite_eq_left (sub_nonneg.mpr ht),show -2*(t-log p) = (log p-t)+(log p-t) by ring,
    exp_add,exp_sub,exp_log hp₀]
  field_simp

lemma traceMoment_measurable : Measurable traceMoment := by
  rw [traceMoment_eq]
  exact Measurable.tsum fun _ => measurable_const.mul
    (pulse_measurable.comp (measurable_id.sub_const _))

theorem traceMoment_bound (t : ℝ) : 0 ≤ traceMoment t ∧ traceMoment t ≤ 3 := by
  have ht := exp_pos t
  rw [traceMoment]
  have hl : 0 ≤ moment (exp t) := Finset.sum_nonneg fun p hp =>
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
      (log_natCast_nonneg p)
  refine ⟨by positivity,?_⟩
  have he := moment_eq ht.le
  have hi : 0 ≤ ∫ u in (0:ℝ)..exp t, theta u :=
    intervalIntegral.integral_nonneg ht.le fun u _ => theta_nonneg u
  have hu := (theta_le_log4_mul_x ht.le).trans (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)] : log 4 ≤ 3) ht.le)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [theta_nonneg (exp t)]

lemma traceMoment_zero (t : ℝ) (ht : t < 0) : traceMoment t = 0 := by
  rw [traceMoment_eq,accumulate]
  have hu (p : Nat.Primes) : pulse (t - log p.val) = 0 :=
    pulse_zero _ (by linarith [log_natCast_nonneg p.val])
  simp only [hu,mul_zero,tsum_zero]

lemma laplace_pulse {z : ℂ} (hz : 0 < z.re) : laplace pulse z = 1/(z+2) := by
  rw [laplace,← exp_integral (z := z+2) (by simp; linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [pulse,ite_eq_left ht.le,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

theorem laplace_moment {z : ℂ} (hz : 0 < z.re) :
    laplace traceMoment z = 1/(z+2) * primeContinuation (1+z) := by
  rw [traceMoment_eq,laplace_accumulate pulse_zero pulse_measurable pulse_bound hz,
    laplace_pulse hz]

def momentMultiplier (P : ℝ) (z : ℂ) : ℂ := z*(z+1)/2 * multiplier P z

theorem momentMultiplier_eq (P : ℝ) {z : ℂ} (hz : 0 < z.re) :
    momentMultiplier P z = (1-Complex.exp (-z*P))/(z+2) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have ho : z+1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  rw [momentMultiplier,multiplier_eq P hn]
  field_simp

lemma momentMultiplier_analytic (P : ℝ) {z : ℂ} (hz : -(1/2) < z.re) :
    AnalyticAt ℂ (momentMultiplier P) z :=
  AnalyticAt.fun_mul (by fun_prop) (multiplier_analytic P hz)

theorem momentMultiplier_visible {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : -(1/2) < z.re)
    (hr : z.re < 0) : momentMultiplier P z ≠ 0 := by
  have hn : z ≠ 0 := by intro h; simp [h] at hr
  have ho : z+1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hn ho) (by norm_num)) (multiplier_visible hp hz hr)

def momentChange (P t : ℝ) : ℝ := traceMoment t - traceMoment (t-P)

theorem momentChange_eq {q : ℝ} (hq : 1 < q) (t : ℝ) :
    momentChange (log q) t = difference q bias (exp t) := by
  rw [momentChange,traceMoment,traceMoment,exp_sub,exp_log (by linarith : 0 < q),
    difference,bias,bias]
  ring

theorem laplace_change {P : ℝ} (hp : 0 < P) {z : ℂ} (hz : 0 < z.re) :
    laplace (momentChange P) z = momentMultiplier P z * primeContinuation (1+z) := by
  have hb (t : ℝ) : |traceMoment t| ≤ 3 := by
    rw [abs_of_nonneg (traceMoment_bound t).1]
    exact (traceMoment_bound t).2
  have hh : Measurable (fun t => traceMoment (t-P)) :=
    traceMoment_measurable.comp (measurable_id.sub_const _)
  have he : laplace (momentChange P) z = laplace traceMoment z -
      laplace (fun t => traceMoment (t-P)) z := by
    unfold laplace momentChange
    simp_rw [Complex.ofReal_sub,sub_mul]
    exact integral_sub (laplace_integrable traceMoment_measurable (fun t _ => hb t) hz)
      (laplace_integrable hh (fun t _ => hb _) hz)
  rw [he,laplace_translate_right traceMoment_zero hp.le,laplace_moment hz,
    momentMultiplier_eq P hz]
  ring

/-- Keep the sign as an arbitrary nonzero real coefficient. -/
theorem zero_free_change {P a α C : ℝ} (hp : 0 < P) (ha : a ≠ 0)
    (hl : 0 < α) (hr : α ≤ 1/2)
    (h : ∀ᶠ t : ℝ in atTop, a * momentChange P t ≤ C * exp (-α*t))
    {ρ : ℂ} (h₁ : 1-α < ρ.re) (h₂ : ρ.re < 1) : riemannZeta ρ ≠ 0 := by
  intro hζ
  let g (t : ℝ) := a * momentChange P t
  let K (z : ℂ) := (a:ℂ) * momentMultiplier P z
  have hm : Measurable g := measurable_const.mul (traceMoment_measurable.sub
    (traceMoment_measurable.comp (measurable_id.sub_const _)))
  have hb (t : ℝ) (_ : 0 ≤ t) : |g t| ≤ |a| * 3 := by
    rw [show g t = a * (traceMoment t - traceMoment (t-P)) from rfl,abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
    have h₃ := traceMoment_bound t
    have h₄ := traceMoment_bound (t-P)
    constructor <;> linarith
  have hk (w : ℂ) (hw : -α < w.re) : AnalyticAt ℂ K w :=
    analyticAt_const.fun_mul (momentMultiplier_analytic P (by linarith))
  have he (w : ℂ) (hw : 0 < w.re) : laplace g w = K w * primeContinuation (1+w) := by
    rw [show laplace g w = a * laplace (momentChange P) w by
          unfold laplace g
          simp_rw [Complex.ofReal_mul,mul_assoc]
          rw [integral_const_mul],laplace_change hp hw]
    exact (mul_assoc ..).symm
  let z := ρ-1
  have hz : -α < z.re := by simp [z]; linarith
  have hz' : z.re < 0 := by simp [z]; linarith
  have hs : riemannZeta (1+z) = 0 := by rw [show 1+z = ρ by unfold z; ring,hζ]
  have hu := hidden_of_upper hl hr hm hb (by simp [K,momentMultiplier]) hk he h hz hz' hs
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha)
    (momentMultiplier_visible hp (by linarith) hz') hu

/-- All fixed logarithmic losses are harmless for zero exclusion.
A lower bound corresponds to a negative coefficient a. -/
theorem difference_strip {q a β k C : ℝ} (hq : 1 < q) (ha : a ≠ 0)
    (hl : 1/2 ≤ β) (hC : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, a * difference q bias x ≤ C * (log x ^ k * x ^ (β-1))) :
    QuasiRiemannHypothesis β := by
  intro ρ _ hr hζ
  by_contra! hlt
  let δ := (ρ.re-β)/2
  let α := 1-β-δ
  have hd : 0 < δ := by unfold δ; linarith
  have hα : 0 < α := by unfold α δ; linarith
  have hα' : α ≤ 1/2 := by unfold α; linarith
  have hρ : 1-α < ρ.re := by unfold α δ; linarith
  refine zero_free_change (log_pos hq) ha hα hα' (C := C) ?_ hρ hr hζ
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k δ hd).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [tendsto_exp_atTop.eventually h,he] with t ht ht'
  rw [momentChange_eq hq]
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [rpow_def_of_pos (exp_pos t),log_exp,show t * (β-1) = -δ*t + -α*t by unfold α; ring,
    exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le (le_of_lt ht')

end
end MathPapers.VonKochPrimeError.Single
