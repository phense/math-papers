module

public import OneSidedSmoothing.HistogramLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The folded uniform cost and its rational cosine differences
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


def baseline (t : ℝ) : ℝ :=
  1/(2*sin (t/2)) - (if t ≤ 1 then 1 else 0)/t

theorem half_pos {t : ℝ} (ht : t ∈ Ioc 0 π) : 0 < 2*sin (t/2) := by
  have := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith [ht.1])
    (show t/2 < π by linarith [ht.2,pi_pos])
  positivity

private theorem base_aux :
    let b := fun t : ℝ ↦ 1/(2*sin (t/2)) - 1/t
    IntegrableOn b (Ioc 0 π) ∧ (∫ t in Ioc 0 π, b t) = log 4 - log π := by
  intro b
  let f := fun t : ℝ ↦ log (sinc (t/4)/(4*cos (t/4)))
  have hp (t : ℝ) (ht : t ∈ Icc 0 π) : 0 < cos (t/4) :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
  have hc : ContinuousOn f (Icc 0 π) := by
    refine ContinuousOn.log (ContinuousOn.div ?_ (by fun_prop) ?_) ?_
    · exact (continuous_sinc.comp (by fun_prop : Continuous (fun t : ℝ ↦ t/4))).continuousOn
    · exact fun t ht ↦ by have := hp t ht; positivity
    · intro t ht
      have := hp t ht
      have := sinc_pos (x := t/4) (abs_lt.mpr ⟨by linarith [ht.1,pi_pos],
        by linarith [ht.2,pi_pos]⟩)
      positivity
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivAt f (b t) t := by
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/4 by linarith [ht.1])
      (show t/4 < π by linarith [ht.2,pi_pos])
    have hcos := hp t (Ioo_subset_Icc_self ht)
    have ht' := ht.1
    have ha := (hasDerivAt_id' t).div_const (4:ℝ)
    have hd := ((ha.sin.log hs.ne').sub (ha.cos.log hcos.ne')).sub
      ((hasDerivAt_id' t).log ht'.ne')
    convert hd.congr_of_eventuallyEq (f₁ := f) ?_ using 1
    · unfold b
      rw [show t/2 = 2*(t/4) by ring,sin_two_mul]
      field_simp
      nlinarith [sin_sq_add_cos_sq (t/4)]
    · filter_upwards [(by fun_prop : ContinuousAt (fun x : ℝ ↦ sin (x/4)) t).eventually
        (Ioi_mem_nhds hs),
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ cos (x/4)) t).eventually (Ioi_mem_nhds hcos),
        Ioi_mem_nhds ht'] with x hx hy hz
      have hz' : 0 < x := hz
      change 0 < sin (x/4) at hx
      change 0 < cos (x/4) at hy
      unfold f
      rw [sinc_of_ne_zero (by positivity),show sin (x/4)/(x/4)/(4*cos (x/4)) =
        sin (x/4) / cos (x/4) / x by field_simp,log_div (by positivity) hz'.ne',
        log_div hx.ne' hy.ne']
      rfl
  have hb (t : ℝ) (ht : t ∈ Ioo 0 π) : 0 ≤ b t := by
    refine sub_nonneg.mpr (one_div_le_one_div_of_le (half_pos (Ioo_subset_Ioc_self ht)) ?_)
    linarith [sin_le (show 0 ≤ t/2 by linarith [ht.1])]
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hb
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr hi)]
  unfold f
  rw [sinc_of_ne_zero (by positivity),sin_pi_div_four,cos_pi_div_four,zero_div,
    sinc_zero,cos_zero,mul_one,show √2 / 2 / (π/4) / (4*(√2/2)) = 1/π by field_simp,
    one_div,one_div,log_inv,log_inv]
  ring

theorem baseline_integral :
    IntegrableOn baseline (Ioc 0 π) ∧ (∫ t in Ioc 0 π, baseline t) = log 4 := by
  have hsub : Ioc 0 π ⊆ Ioi 0 := fun _ h ↦ h.1
  obtain ⟨hi,he⟩ := charge_integral zero_lt_one pi_pos
  rw [div_one,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    (by
      intro x hx
      have h : π < x := lt_of_not_ge (fun h ↦ hx.2 ⟨hx.1,h⟩)
      simp [charge,h.not_ge,show ¬x ≤ 1 by linarith [pi_gt_three]])] at he
  let b := fun t : ℝ ↦ 1/(2*sin (t/2)) - 1/t
  obtain ⟨hbi,hbe⟩ := base_aux
  have hg : EqOn baseline (fun t ↦ b t + charge 1 π t) (Ioc 0 π) := by
    intro x hx
    unfold baseline b charge
    simp only [ite_eq_left hx.2]
    ring
  refine ⟨(hbi.add (hi.mono_set hsub)).congr_fun hg.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hg,integral_add hbi (hi.mono_set hsub),he,hbe]
  ring

def loss (n : ℕ) (t : ℝ) : ℝ := (1-cos (n*t))/(2*sin (t/2))

def oddSum : ℕ → ℝ
  | 0 => 0
  | n+1 => oddSum n + 2/(2*(n:ℝ)+1)

theorem loss_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) : 0 ≤ loss n t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (half_pos ht).le

theorem loss_succ (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    loss (n+1) t = loss n t + sin ((n+1/2)*t) := by
  apply sub_eq_iff_eq_add'.mp
  unfold loss
  rw [← sub_div,sub_sub_sub_cancel_left,cos_sub_cos]
  push_cast
  rw [show (n*t + (n+1)*t)/2 = (n+1/2)*t by ring,
    show (n*t - (n+1)*t)/2 = -(t/2) by ring,sin_neg]
  exact (div_eq_iff (half_pos ht).ne').mpr (by ring)

private theorem half_integral (n : ℕ) :
    (∫ t in Ioc 0 π, sin ((n+1/2)*t)) = 2/(2*(n:ℝ)+1) := by
  let c : ℝ := n+1/2
  have hc : 0 < c := by unfold c; positivity
  have hd (t : ℝ) : HasDerivAt (fun x ↦ -cos (c*x)/c) (sin (c*t)) t := by
    convert (((hasDerivAt_id' t).const_mul c).cos.neg.div_const c) using 1
    field_simp
  have hg : cos (c*π) = 0 := by
    unfold c
    rw [add_mul,show 1/2*π = π/2 by ring,cos_add,cos_pi_div_two,sin_nat_mul_pi]
    ring
  change (∫ t in Ioc 0 π, sin (c*t)) = _
  rw [← intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hd t) (Continuous.intervalIntegrable (by fun_prop) _ _),hg,mul_zero,cos_zero]
  dsimp [c]
  field_simp
  ring

theorem loss_integral (n : ℕ) :
    IntegrableOn (loss n) (Ioc 0 π) ∧ (∫ t in Ioc 0 π, loss n t) = oddSum n := by
  induction n with
  | zero =>
    rw [show loss 0 = fun _ ↦ 0 by funext; simp [loss]]
    simp [oddSum]
  | succ n ih =>
    have hs : IntegrableOn (fun t : ℝ ↦ sin ((n+1/2)*t)) (Ioc 0 π) :=
      (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have he : EqOn (loss (n+1)) (fun t ↦ loss n t + sin ((n+1/2)*t)) (Ioc 0 π) :=
      fun _ ht ↦ loss_succ n ht
    refine ⟨(ih.1.add hs).congr_fun he.symm measurableSet_Ioc,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc he,integral_add ih.1 hs,ih.2,half_integral,oddSum]

end Histogram

end MathPapers.OneSidedSmoothing
