-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.First
import Mathlib.Tactic

/-!
# The scalar upper bound forces the spatial limit

The arithmetic input to this implication is the first Fourier coefficient.
Once the total is bounded, all the oriented arcs have their prescribed
limits. Positivity then bounds the entire remainder.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set
open scoped BoundedContinuousFunction

def totalMass (N : ℕ) := mass N (fun _ ↦ 1) (Icc 0 1)

theorem totalMass_eq (N : ℕ) :
    totalMass N = (∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ)^3 := by
  simp only [totalMass, mass, one_mul]

def Upper : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, totalMass N ≤ C₄ + ε

theorem Upper.localization (h : Upper) : Nonempty Localization :=
  localization_of_bounded (h 1 zero_lt_one)

theorem Upper.profile (h : Upper) :
    IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ)) ∧ 0 < I := by
  obtain ⟨b⟩ := h.localization
  exact ⟨b.integrable,profile_pos_of_integrable b.integrable⟩

theorem paired_total : I * ∑' q, pair (fun _ ↦ 1) q = C₄ := by
  simp only [pair_const, tsum_mul_left, total_eq]
  ring

theorem Localization.arc_total (b : Localization) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (arcs N)) atTop (𝓝 C₄) := by
  rw [← paired_total]
  exact b.arc_limit continuousOn_const

/-- At bounded total mass any excess above the target comes from outside the arcs. -/
theorem defect_of_bounded {K : ℝ} (hK : ∀ᶠ N in atTop, totalMass N ≤ K)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1) - mass N g (rest N)) atTop (𝓝 (I * ∑' q, pair g q)) := by
  obtain ⟨b⟩ := localization_of_bounded hK
  refine (b.arc_limit hg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact eq_sub_iff_add_eq.mpr (split_mass hn hg)

theorem lower_of_bounded {K : ℝ} (hK : ∀ᶠ N in atTop, totalMass N ≤ K)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    {a : ℝ} (ha : a < I * ∑' q, pair g q) :
    ∀ᶠ N in atTop, a < mass N g (Icc 0 1) := by
  filter_upwards [(defect_of_bounded hK hg).eventually (lt_mem_nhds ha)] with N hN
  refine hN.trans_le (sub_le_self _ ?_)
  exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_forall_mem (measurable_rest N)
    fun x hx ↦ mul_nonneg (hpos x hx.1) (fourth_nonneg _))) (by positivity)

theorem Upper.rest_limit (h : Upper) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (rest N)) atTop (𝓝 0) := by
  obtain ⟨b⟩ := h.localization
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
    ha.trans_le (mass_one_nonneg _ _), ?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, h (ε/2) (by linarith),
    b.arc_total.eventually (lt_mem_nhds (show C₄-ε/2 < C₄ by linarith))] with N hn hm ha
  change mass N (fun _ ↦ 1) (Icc 0 1) ≤ C₄ + ε/2 at hm
  rw [← split_mass hn continuousOn_const] at hm
  change C₄-ε/2 < mass N (fun _ ↦ 1) (arcs N) at ha
  linarith

theorem Upper.paired (h : Upper) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (Icc 0 1)) atTop (𝓝 (I * ∑' q, pair g q)) := by
  have he := (defect_of_bounded (h 1 zero_lt_one) hg).add (rest_test_of_zero h.rest_limit hg)
  simpa only [add_zero, sub_add_cancel] using he

theorem Upper.total (h : Upper) : Tendsto totalMass atTop (𝓝 C₄) := by
  rw [← paired_total]
  exact h.paired continuousOn_const

theorem upper_iff_total : Upper ↔ Tendsto totalMass atTop (𝓝 C₄) := by
  refine ⟨Upper.total,fun h ε hε ↦ ?_⟩
  exact (h.eventually (gt_mem_nhds (lt_add_of_pos_right C₄ hε))).mono fun _ ht ↦ ht.le

theorem upper_iff_interval : Upper ↔ Tendsto source atTop (𝓝 intervalTarget) := by
  constructor
  · intro h
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
    simp only [source_integral,intervalTarget_integral]
    exact h.paired g.continuous.continuousOn
  · intro h
    apply upper_iff_total.mpr
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (1 : ℝ →ᵇ ℝ)
    simp only [source_integral,intervalTarget_integral] at ht
    rw [← paired_total]
    exact ht

theorem upper_iff_circle : Upper ↔ Tendsto circleSource atTop (𝓝 circleTarget) := by
  constructor
  · intro h
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
    simp only [circleSource_integral,circleTarget_integral]
    have ht := h.paired (g.continuous.comp continuous_quotient).continuousOn
    have he : (∑' q, pair (g ∘ quotient) q) = 2 * ∑' q, atom (g ∘ quotient) q := by
      rw [← tsum_mul_left]
      exact tsum_congr (pair_circle (congrArg g quotient_endpoints))
    rw [he, ← mul_assoc, mul_comm I 2] at ht
    exact ht
  · intro h
    apply upper_iff_total.mpr
    have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (1 : Circle →ᵇ ℝ)
    simp only [circleSource_integral,circleTarget_integral] at ht
    change Tendsto totalMass atTop (𝓝 (2 * I * ∑' q, atom (fun _ ↦ 1) q)) at ht
    simpa only [atom_const,total_eq] using ht

theorem upper_of_cancellation (hcanc : Cancellation) : Upper :=
  upper_iff_circle.mpr (weak_circle_of_cancellation hcanc)

theorem upper_of_rh (rh : RiemannHypothesis) : Upper :=
  upper_iff_circle.mpr (weak_circle_of_rh rh)

end FareyFourthMoment
