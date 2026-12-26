module

public import SignedAbelRemainder.Inversion
public import VonKochPrimeError.Signed

/-! # The Abel integral and its action on primitives -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open Chebyshev VonKochPrimeError

def weighted (r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := prim (fun v ↦ f v * wt r v)

/-- Argument u is log x. The constant c is the value at log 2. -/
def D (r c u : ℝ) : ℝ := c + weighted r (fun v ↦ theta (exp v) - exp v) u

/-- Pole integral, before multiplication by the Möbius coefficient. -/
def I (r : ℝ) (j : ℕ) : ℝ → ℝ := prim (scale (speed j) r)

def psiIntegral (r : ℝ) (j : ℕ) : ℝ → ℝ := weighted r (rootPsi j)

/-- Result of moving a derivative from F to the weight. -/
def action (r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  F u * wt r u - F b * wt r b + r * weighted (r+1) F u

lemma Local.mul_wt {f : ℝ → ℝ} (hf : Local f) (r : ℝ) :
    Local (fun v ↦ f v * wt r v) :=
  fun u hu ↦ (hf u hu).mul_continuousOn (wt_cont r b_pos hu)

lemma thetaLocal : Local (fun v ↦ theta (exp v)) :=
  fun _ _ ↦ (theta_mono.comp exp_monotone).intervalIntegrable

lemma psiLocal (j : ℕ) : Local (rootPsi j) := by
  have hm : Monotone (rootPsi j) := by
    intro x y h
    exact psi_mono (exp_monotone (mul_le_mul_of_nonneg_left h (by unfold speed; positivity)))
  exact fun _ _ ↦ hm.intervalIntegrable

lemma diffLocal : Local (fun v ↦ theta (exp v) - exp v) := by
  intro u hu
  exact (thetaLocal u hu).sub (continuous_exp.intervalIntegrable _ _)

lemma D_cont (r c : ℝ) {u : ℝ} (hu : b ≤ u) : ContinuousOn (D r c) (Icc b u) :=
  continuousOn_const.add (prim_cont (diffLocal.mul_wt r) hu)

/-- Specialization to the signed error with the integral from 2 in Paper 02. -/
theorem D_two {u : ℝ} (hu : b ≤ u) : D 2 (2/b) u = defect (exp u) := by
  have he : exp b = 2 := exp_log (by norm_num)
  have he2 : 2 ≤ exp u := he ▸ exp_monotone hu
  have hc : ContinuousOn defect (Icc 2 (exp u)) := by
    have hc' := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_theta_sub_div_mul_log_sq he2) left_mem_uIcc
    rw [uIcc_of_le he2] at hc'
    exact ((continuousOn_const (c := 2 / log 2)).add hc').congr fun t ht ↦ defect_eq ht.1
  have hcomp : ContinuousOn (defect ∘ exp) (Icc b u) := hc.comp continuous_exp.continuousOn
    (fun t ht ↦ ⟨he ▸ exp_monotone ht.1,exp_monotone ht.2⟩)
  have hh : ∀ t ∈ Ioo b u, HasDerivWithinAt (defect ∘ exp)
      ((theta (exp t) - exp t)*wt 2 t) (Ioi t) t := by
    intro t ht
    have hp := exp_pos t
    have h2 : 2 ≤ exp t := he ▸ exp_monotone ht.1.le
    refine ((right_defect h2).comp t (hasDerivAt_exp t).hasDerivWithinAt
      (fun s hs ↦ (exp_monotone (le_of_lt hs)))).congr_deriv ?_
    rw [wt, rpow_neg (b_pos.trans ht.1).le,rpow_two,log_exp]
    field_simp
  have ht := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu hcomp hh
    (diffLocal.mul_wt 2 u hu)
  have h0 : defect (exp b) = 2/b := by
    rw [he,defect_eq (by norm_num : (2:ℝ) ≤ 2),intervalIntegral.integral_same,add_zero]; rfl
  change 2/b + (∫ t in b..u, (theta (exp t) - exp t)*wt 2 t) = _
  rw [ht,Function.comp_apply,Function.comp_apply,h0,add_sub_cancel]

lemma weighted_sub {f g : ℝ → ℝ} (hf : Local f) (hg : Local g)
    (r : ℝ) {u : ℝ} (hu : b ≤ u) :
    weighted r (fun t ↦ f t - g t) u = weighted r f u - weighted r g u := by
  unfold weighted prim
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub (hf.mul_wt r u hu) (hg.mul_wt r u hu)

lemma weighted_const_mul (r c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    weighted r (fun t ↦ c * f t) u = c * weighted r f u := by
  unfold weighted prim
  simp_rw [mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

lemma action_sub {f g : ℝ → ℝ} (hf : Local f) (hg : Local g)
    (r : ℝ) {u : ℝ} (hu : b ≤ u) :
    action r (fun v ↦ f v - g v) u = action r f u - action r g u := by
  unfold action
  rw [weighted_sub hf hg _ hu]
  ring

lemma action_const_mul (r c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    action r (fun t ↦ c * f t) u = c * action r f u := by
  unfold action
  rw [weighted_const_mul]
  ring

lemma action_deriv {F f : ℝ → ℝ} {u : ℝ} (hu : b ≤ u)
    (hc : ContinuousOn F (Icc b u))
    (h : ∀ v ∈ Ioo b u, HasDerivWithinAt F (f v) (Ioi v) v) (hf : Local f) (r : ℝ) :
    action r F u = weighted r f u := by
  have hd : ∀ v ∈ Ioo (min b u) (max b u),
      HasDerivWithinAt (wt r) (-r * wt (r+1) v) (Ioi v) v := by
    rw [min_eq_left hu,max_eq_right hu]
    exact fun v hv ↦ (wt_deriv r (b_pos.trans hv.1)).hasDerivWithinAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := wt r) (v := F) (u' := fun t ↦ -r * wt (r+1) t) (v' := f)
    (wt_cont r b_pos hu) (by rwa [uIcc_of_le hu]) hd
    (by rwa [min_eq_left hu,max_eq_right hu])
    ((wt_cont (r+1) b_pos hu).intervalIntegrable.const_mul (-r)) (hf u hu)
  simp_rw [mul_comm (wt r _) _,mul_assoc (-r),mul_comm (wt (r+1) _) _] at he
  rw [intervalIntegral.integral_const_mul] at he
  unfold action weighted prim
  linarith

private lemma finite_local (N : ℕ) :
    Local (fun v ↦ ∑ j ∈ Finset.Icc 1 N, mob j * rootPsi j v) := by
  intro u hu
  have he : (fun v ↦ ∑ j ∈ Finset.Icc 1 N, mob j * rootPsi j v) =
      ∑ j ∈ Finset.Icc 1 N, fun v ↦ mob j * rootPsi j v := by
    funext v
    rw [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum _ (fun j _ ↦ (psiLocal j u hu).const_mul _)

lemma omitted_local (N : ℕ) : Local (omitted N) :=
  fun u hu ↦ (thetaLocal u hu).sub (finite_local N u hu)

/-- Exact equality after separating the moving cutoff from the fixed finite sum. -/
theorem integrated_inversion (r c : ℝ) (N : ℕ) {u : ℝ} (hu : b ≤ u) :
    D r c u = c + weighted r (omitted N) u +
      (∑ j ∈ Finset.Icc 1 N, mob j * psiIntegral r j u) - I r 1 u := by
  have hw : weighted r (fun v ↦ ∑ j ∈ Finset.Icc 1 N, mob j * rootPsi j v) u =
      ∑ j ∈ Finset.Icc 1 N, mob j * psiIntegral r j u := by
    unfold psiIntegral weighted prim
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [intervalIntegral.integral_finsetSum (f := fun j v ↦ mob j * (rootPsi j v * wt r v))
      (fun j _ ↦ ((psiLocal j).mul_wt r u hu).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
  have he : I r 1 u = weighted r exp u := by
    unfold I weighted
    have he' : scale (speed 1) r = fun v ↦ exp v * wt r v := by funext v; simp [scale,speed]
    rw [he']
  unfold D omitted
  rw [weighted_sub thetaLocal (fun _ _ ↦ (continuous_exp.intervalIntegrable _ _)) _ hu,
    weighted_sub thetaLocal (finite_local N) _ hu, hw, he]
  ring

theorem weighted_tail (r : ℝ) (N : ℕ) :
    weighted r (omitted N) =O[atTop] scale (speed (N+1)) r :=
  prim_bound (speed_pos (by omega)) ((omitted_local N).mul_wt r)
    ((omitted_bound N).mul (isBigO_refl (wt r) atTop))

end
end MathPapers.SignedAbel
