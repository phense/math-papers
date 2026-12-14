module

public import VonKochPrimeError.SingleRiesz
public import VonKochPrimeError.SingleTransform

/-!
# The sign of a single admissible window

An explicit two-sided bound for the deficit holds simultaneously for
all periods, including periods varying with time. For the converse it
suffices to know its eventual weak sign at just one fixed period.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- An elementary integral comparison with the exponential. -/
private lemma compare {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : MonotoneOn f (Icc a b) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) hc.continuousOn (f' := g)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hn t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma exp_deriv (C t : ℝ) :
    HasDerivAt (fun u : ℝ => u + 2*C*exp (-u/2)) (1-C*exp (-t/2)) t := by
  have h := (hasDerivAt_id' t).add ((((hasDerivAt_id' t).neg.div_const 2).exp).const_mul (2*C))
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- Write x = exp t and y = exp (t-P). For any x ≥ y ≥ 2·10⁸ the
deficit lies between 2/5 and 10 times 1/√y - 1/√x. -/
theorem gap (rh : RiemannHypothesis) {P t : ℝ} (hp : 0 ≤ P)
    (ht : 200000000 ≤ exp (t-P)) :
    2/5 * (exp (-(t-P)/2) - exp (-t/2)) ≤ P - sample P t ∧
    P - sample P t ≤ 10 * (exp (-(t-P)/2) - exp (-t/2)) := by
  have ha : t-P ≤ t := by linarith
  have he (u : ℝ) (hu : u ∈ Icc (t-P) t) := rate_gap rh (ht.trans (exp_le_exp.mpr hu.1))
  unfold sample
  constructor
  · have hh := compare ha (fun u => (exp_deriv (1/5) u).sub (accumulate_deriv u))
      (fun u hu => by linarith [(he u hu).1])
    dsimp at hh
    linarith
  · have hh := compare ha (fun u => (accumulate_deriv u).sub (exp_deriv 5 u))
      (fun u hu => by linarith [(he u hu).2])
    dsimp at hh
    linarith

/-- The antiderivative of the discrepancy in logarithmic time. -/
def residual (t : ℝ) : ℝ := t - accumulate ramp t

lemma residual_sub (P t : ℝ) : residual t - residual (t-P) = P - sample P t := by
  unfold residual sample
  ring

lemma residual_deriv (t : ℝ) : HasDerivAt residual (1 - accumulate rate t) t :=
  (hasDerivAt_id' t).sub (accumulate_deriv t)

/-- The expected mass minus the accumulated prime weight is strictly
increasing on the entire real line. -/
theorem residual_strict (rh : RiemannHypothesis) : StrictMono residual := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(residual_deriv t).deriv]
  exact sub_pos.mpr (rate_strict rh t)

theorem strict (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P) (t : ℝ) :
    sample P t < P := by
  have hh := residual_strict rh (show t-P < t by linarith)
  exact sub_pos.mp (by rw [← residual_sub]; exact sub_pos.mpr hh)

theorem sign_iff_rh {P : ℝ} (hp : 0 < P) :
    (∀ᶠ t : ℝ in atTop, sample P t ≤ P) ↔ RiemannHypothesis :=
  ⟨rh_of_sign hp,fun rh => Eventually.of_forall fun t => (strict rh hp t).le⟩

theorem strict_iff_rh {P : ℝ} (hp : 0 < P) :
    (∀ t : ℝ, sample P t < P) ↔ RiemannHypothesis :=
  ⟨fun h => rh_of_sign hp (Eventually.of_forall fun t => (h t).le),fun rh => strict rh hp⟩

theorem saving (rh : RiemannHypothesis) {P t : ℝ} (hp : 0 ≤ P) (ht : P ≤ t) :
    2/5 * (exp (-(t-P)/2) - exp (-t/2)) ≤ P - sample P t := by
  have hh := compare (show t-P ≤ t by linarith)
    (fun u => (exp_deriv (1/5) u).sub (accumulate_deriv u))
    (fun u hu => by linarith [rate_saving rh (show 0 ≤ u by linarith [hu.1])])
  dsimp at hh
  unfold sample
  linarith

/-- The gap has exactly the inverse square root order for each fixed
positive period, uniformly in t beyond the stated threshold. -/
theorem scaled_gap (rh : RiemannHypothesis) {P t : ℝ} (hp : 0 ≤ P)
    (ht : 200000000 ≤ exp (t-P)) :
    2/5 * (exp (P/2) - 1) ≤ exp (t/2) * (P - sample P t) ∧
    exp (t/2) * (P - sample P t) ≤ 10 * (exp (P/2) - 1) := by
  have he : exp (t/2) * (exp (-(t-P)/2) - exp (-t/2)) = exp (P/2) - 1 := by
    rw [mul_sub,← exp_add,← exp_add,show t/2 + -(t-P)/2 = P/2 by ring,
      show t/2 + -t/2 = 0 by ring,exp_zero]
  obtain ⟨hl,hu⟩ := gap rh hp ht
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (exp_pos (t/2)).le]
  · linarith [mul_le_mul_of_nonneg_left hu (exp_pos (t/2)).le]

/-- A one-sided eventual bound for the weighted Riesz mean implies
the weak sign of every fixed difference of ramps. -/
theorem rh_of_riesz (h : ∀ᶠ x : ℝ in atTop, riesz x ≤ x^2/2) :
    RiemannHypothesis := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_exp_atTop.eventually h)
  refine rh_of_sign one_pos ?_
  filter_upwards [eventually_ge_atTop (T+1)] with t ht
  have hh := compare (show t-1 ≤ t by linarith) residual_deriv (by
    intro u hu
    have hg : riesz (exp u) ≤ (exp u)^2/2 := hT u (by linarith [hu.1])
    rw [rate_eq]
    have hp := exp_pos u
    field_simp
    linarith)
  rw [← sub_nonneg,← residual_sub]
  exact sub_nonneg.mpr hh

/-- Only the eventual weak sign is needed in the converse of the
integrated theta criterion. -/
theorem rh_of_theta_integral
    (h : ∀ᶠ x : ℝ in atTop, (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) ≤ 0) :
    RiemannHypothesis := by
  apply rh_of_riesz
  filter_upwards [h,eventually_ge_atTop 2] with x hx hx'
  rw [theta_integral_eq] at hx
  linarith [(riesz_loss hx').1]

/-- Johnston's Theorem 1.2 with a converse via the fixed window. -/
theorem johnston_iff_rh :
    (∀ x : ℝ, 2 < x → (∫ t in (2:ℝ)..x, Chebyshev.theta t - t) < 0) ↔
      RiemannHypothesis := by
  refine ⟨fun h => rh_of_theta_integral ?_,fun rh _ hx => theta_negative rh hx⟩
  filter_upwards [eventually_gt_atTop 2] with x hx
  exact (h x hx).le

end
end MathPapers.VonKochPrimeError.Single
