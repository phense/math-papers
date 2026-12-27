-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Contact. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Action
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Complementary slackness with a strict margin
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {p : ℝ → ℝ}

variable {H : ℝ → ℝ} {k : ℝ}

theorem test_density (h : ∀ {q}, Window q → k ≤ ∫ x, H x * q x) {s : Set ℝ} (hs : MeasurableSet s)
    (hi : s ⊆ Ioo (0 : ℝ) 1) :
    (∫ _ in s, k) ≤ ∫ x in s, H x := by
  by_cases hz : volume s = 0
  · rw [Measure.restrict_eq_zero.mpr hz]; simp
  have hf : volume s ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hi) (by rw [Real.volume_Ioo]; finiteness))
  have ha : 0 < volume.real s := ENNReal.toReal_pos hz hf
  let q := s.indicator (fun _ ↦ (volume.real s)⁻¹)
  have hq : Window q := by
    refine ⟨⟨(integrableOn_const hf).integrable_indicator hs,
      memLp_indicator_const _ hs.nullMeasurableSet _ (Or.inr hf)⟩, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ s
      · rw [show q x = _ from indicator_of_mem hx _]; exact (inv_pos.mpr ha).le
      · rw [show q x = 0 from indicator_of_notMem hx _]
    · exact fun x hx ↦ indicator_of_notMem (fun hy ↦ hx (hi hy)) _
    · unfold q
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_inv_cancel₀ ha.ne']
  have hu := h hq
  have he : (fun x ↦ H x * q x) =
      s.indicator (fun x ↦ H x * (volume.real s)⁻¹) := by
    funext x; simp [q, Set.indicator]
  rw [he, integral_indicator hs, integral_mul_const, ← div_eq_mul_inv, le_div_iff₀ ha] at hu
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact hu

theorem lower_of_tests (h : ∀ {q}, Window q → k ≤ ∫ x, H x * q x)
    (hi : IntegrableOn H (Ioo 0 1)) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → k ≤ H x := by
  rw [← ae_restrict_iff' measurableSet_Ioo]
  refine ae_le_of_forall_setIntegral_le (integrable_const _) hi ?_
  intro s hs _
  rw [Measure.restrict_restrict hs]
  exact test_density h (hs.inter measurableSet_Ioo) inter_subset_right

theorem Window.contact_of_tests (hp : Window p)
    (hi : Integrable (fun x ↦ H x * p x)) (he : (∫ x, H x * p x) = k)
    (hl : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → k ≤ H x)
    (hp' : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → 0 < p x) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → H x = k := by
  let f (x : ℝ) := H x * p x - k * p x
  have hf : Integrable f := hi.sub (hp.l1.const_mul _)
  have hn : 0 ≤ᵐ[volume] f := by
    filter_upwards [hl] with x hx
    by_cases h' : x ∈ Ioo (0 : ℝ) 1
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hx h') (hp.nn x))
    · simp [f,hp.off x h']
  have hz : (∫ x, f x) = 0 := by
    unfold f
    rw [integral_sub hi (hp.l1.const_mul _),integral_const_mul,hp.mass,he,mul_one,sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hf).mp hz,hp'] with x hx ht hx'
  exact mul_right_cancel₀ (ht hx').ne' (sub_eq_zero.mp hx)

theorem Best.lower (h : Best p) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → level p ≤ potential p x := by
  have hi : IntegrableOn (potential p) (Ioo 0 1) :=
    (h.1.l1.integrableOn.div_const _).add
      (h.1.rest_continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  exact lower_of_tests h.variational hi

theorem Best.positive (h : Best p) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → 1/70 ≤ p x := by
  filter_upwards [h.lower] with x hx h'
  have hu := hx h'
  unfold potential at hu
  linarith [h.1.margin h'.1.le]

theorem Best.contact (h : Best p) :
    ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → potential p x = level p :=
  h.1.contact_of_tests (h.1.potential_integrable h.1.toBoth) rfl h.lower
    (h.positive.mono fun _ hx hy ↦ lt_of_lt_of_le (by norm_num) (hx hy))

/-- The contact equation fixes a particular continuous profile. -/
theorem Best.canonical (h : Best p) :
    p =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator (fun x ↦ 2*(level p - rest p x)) := by
  filter_upwards [h.contact] with x hx
  by_cases h' : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h']
    have hh := hx h'
    unfold potential at hh
    linarith
  · rw [indicator_of_notMem h', h.1.off x h']

theorem Best.profile_bounds (h : Best p) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ x ≥ 0, (∫ y, p y^2) / 20 ≤ g x ∧ g x ≤ 2 * level p) ∧
      p =ᵐ[volume] (Ioo (0 : ℝ) 1).indicator g := by
  refine ⟨fun x ↦ 2*(level p - rest p x),?_,fun x hx ↦ ?_,h.canonical⟩
  · exact continuous_const.mul (continuous_const.sub h.1.rest_continuous)
  constructor <;> linarith only [h.1.ray_margin x,h.1.rest_nonneg hx]

end MathPapers.FiniteBandFourierOptimization
