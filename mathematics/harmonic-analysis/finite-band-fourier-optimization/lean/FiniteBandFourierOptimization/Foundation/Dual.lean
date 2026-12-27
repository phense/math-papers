-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Dual. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Smoothing

/-!
# The exact dual identity for arbitrary finite-cost half-line laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {p u : ℝ → ℝ} {ν μ : Measure ℝ}

/-- The linear term left after pairing with the norming multiplier. -/
def linearTerm (p u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (conj (phase (hat p t)) * hat u t).re

theorem Variation.both (hu : Variation ν μ u) : Both u := by
  refine ⟨hu.l1, (memLp_two_iff_integrable_sq hu.l1.aestronglyMeasurable).mpr ?_⟩
  simp only [sq]
  exact hu.l1.mul_bdd hu.l1.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact hu.bound x)

theorem Window.linear_integrable (hp : Window p) (hu : Both u) (hf : Integrable (hat u)) :
    Integrable (linearTerm p u) := by
  have hc := continuous_hat hp.l1
  have hv := continuous_hat hu.l1
  have hi : Integrable (fun t ↦ conj (phase (hat p t)) * hat u t) :=
    hf.bdd_mul (by apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun _ ↦ by rw [Complex.norm_conj, phase_norm])
  exact hi.re

theorem Variation.integrable_linear (hu : Variation ν μ u) (hp : Window p) :
    Integrable (linearTerm p u) :=
  hp.linear_integrable hu.both hu.fourier

theorem linear_even (p u : ℝ → ℝ) (t : ℝ) : linearTerm p u (-t) = linearTerm p u t := by
  simp only [linearTerm, hat_neg, phase_conj, ← map_mul, Complex.conj_re]

theorem Window.linear_whole (hp : Window p) (hu : Both u) (hf : Integrable (hat u))
    (hc : ContinuousAt u 0) :
    (∫ t in Ioi 0, linearTerm p u t) = π*u 0 - π*(∫ x, potential p x * u x) +
      (∫ t, (hat p t * hat u t).re)/4 := by
  have he (t : ℝ) :
      slope (hat p t) (hat u t) = (hat u t).re - linearTerm p u t := by
    simp only [slope, linearTerm, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hh := hp.pair_whole hu
  simp only [he] at hh
  have hi : Integrable (fun t ↦ (hat u t).re) volume := hf.re
  have hj : Integrable (linearTerm p u) volume := hp.linear_integrable hu hf
  rw [integral_sub hi hj, ← back_zero hf,back_hat hu.l1 hf hc, integral_even_half hj (linear_even p u)] at hh
  linarith

theorem Variation.dual_linear (hu : Variation ν μ u) (hp : Window p) :
    (∫ t in Ioi 0, linearTerm p u t) = -π * ∫ x, potential p x * u x := by
  rw [hp.linear_whole hu.both hu.fourier hu.continuous.continuousAt,
    hp.convolution_zero hu.both hu.left,hu.left 0 le_rfl]
  ring

def paired (p : ℝ → ℝ) (ν : Measure ℝ) (t : ℝ) : ℂ :=
  (-Complex.I * conj (phase (hat p t))) * charFun ν t

def defect (p : ℝ → ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ :=
  (‖charFun ν t‖ - (paired p ν t).re) / t

theorem norm_paired (p : ℝ → ℝ) (ν : Measure ℝ) (t : ℝ) : ‖paired p ν t‖ = ‖charFun ν t‖ := by
  simp [paired, phase_norm]

theorem defect_nonneg (p : ℝ → ℝ) (ν : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ defect p ν t := by
  unfold defect
  rw [← norm_paired p ν t]
  exact div_nonneg (sub_nonneg.mpr (Complex.re_le_norm _)) ht.le

theorem Variation.paired_eq (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    {t : ℝ} (ht : 0 < t) :
    paired p ν t = (‖charFun (law (smooth p)) t‖ : ℂ) +
      (t : ℂ) * (conj (phase (hat p t)) * hat u t) := by
  rw [paired, ← hp.norming ht]
  linear_combination Complex.I * conj (phase (hat p t)) * hu.char t -
    (t : ℂ) * conj (phase (hat p t)) * hat u t * Complex.I_sq

theorem Variation.cost_split (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    {t : ℝ} (ht : 0 < t) :
    defect p ν t = (kernel ν t - kernel (law (smooth p)) t) - linearTerm p u t := by
  rw [defect, hu.paired_eq hp ht, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  unfold kernel linearTerm
  field_simp
  ring

theorem Variation.dual (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (fn : FiniteCost ν) :
    IntegrableOn (defect p ν) (Ioi 0) ∧
    J ν - J (law (smooth p)) =
      (∫ t in Ioi 0, defect p ν t) - π * ∫ x, potential p x * u x := by
  have fm := hp.smooth_window.finite
  have hi := (hu.integrable_linear hp).integrableOn (s := Ioi 0)
  have he : defect p ν =ᵐ[volume.restrict (Ioi 0)]
      (kernel ν - kernel (law (smooth p))) - linearTerm p u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hu.cost_split hp ht
  refine ⟨((fn.sub fm).sub hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hs : IntegrableOn (fun t ↦ kernel ν t - kernel (law (smooth p)) t) (Ioi 0) := fn.sub fm
  simp only [Pi.sub_apply, integral_sub hs hi, integral_sub fn fm, hu.dual_linear hp, J]
  ring

theorem Variation.tail (hu : Variation ν (law (smooth p)) u) (hp : Window p) :
    ∀ᵐ x, 1 ≤ x → 0 ≤ u x := by
  filter_upwards [hu.rep] with x hx hx'
  rw [hx, Pi.sub_apply, hp.smooth_window.surv_right hx', sub_zero]
  exact surv_nonneg _ _

def exterior (u : ℝ → ℝ) := (Ici (1 : ℝ)).indicator u

def outsideMass (u : ℝ → ℝ) := ∫ x, exterior u x

theorem Variation.exterior_bounds (hu : Variation ν (law (smooth p)) u) (hp : Window p) :
    ∀ᵐ x, 0 ≤ exterior u x ∧ exterior u x ≤ surv ν x := by
  filter_upwards [hu.rep] with x hx
  by_cases hy : x ∈ Ici (1 : ℝ)
  · rw [exterior, indicator_of_mem hy, hx, Pi.sub_apply, hp.smooth_window.surv_right hy,
      sub_zero]
    exact ⟨surv_nonneg _ _,le_rfl⟩
  · rw [exterior, indicator_of_notMem hy]
    exact ⟨le_rfl,surv_nonneg _ _⟩

/-- Only the contact level and the exterior margin are needed here.
The same comparison applies to spectrally weighted problems. -/
theorem Variation.contact_bound {a k c : ℝ} {H : ℝ → ℝ}
    (hu : Variation ν (law (smooth p)) u) (hp : Window p) (hn : LawAt ν a)
    (hiH : Integrable (fun x ↦ H x * u x))
    (hH : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 → H x = k) (hm : ∀ x ≥ 1, H x ≤ k-c) :
    (∫ x, H x * u x) ≤ k * (a - first (smooth p)) - c * outsideMass u := by
  have ho : Integrable (exterior u) := hu.l1.indicator measurableSet_Ici
  have hi := hu.integral hn hp.smooth_window.at_first
  have hh : (∫ x, H x * u x) ≤ ∫ x, k * u x - c*exterior u x := by
    refine integral_mono_ae hiH
      ((hu.l1.const_mul _).sub (ho.const_mul _)) ?_
    filter_upwards [hH, hu.tail hp] with x hc ht
    rcases lt_or_ge x 1 with hy | hy
    · rw [exterior, indicator_of_notMem (notMem_Ici.mpr hy), mul_zero, sub_zero]
      rcases le_or_gt x 0 with hx | hx
      · simp [hu.left x hx]
      · rw [hc ⟨hx,hy⟩]
    · rw [exterior, indicator_of_mem (mem_Ici.mpr hy), ← sub_mul]
      exact mul_le_mul_of_nonneg_right (hm x hy) (ht hy)
  rw [integral_sub (hu.l1.const_mul _) (ho.const_mul _), integral_const_mul,
    integral_const_mul, hi] at hh
  exact hh

theorem Best.free_dual (h : Best p) {a : ℝ} (hu : Variation ν (law (smooth p)) u)
    (hn : LawAt ν a) (fn : FiniteCost ν) :
    (∫ t in Ioi 0, defect p ν t) + π/140 * outsideMass u ≤
      J ν - J (law (smooth p)) + π * level p * (a - first (smooth p)) := by
  have hp := h.1
  have hh := hu.contact_bound (k := level p) (c := 1/140) hp hn
    (hp.potential_integrable hu.both) h.contact (fun x hx ↦ by
      rw [potential, hp.off x (fun hr ↦ hx.not_gt hr.2), zero_div, zero_add]
      linarith [hp.margin (zero_le_one.trans hx)])
  rw [(hu.dual hp fn).2]
  linarith [mul_le_mul_of_nonneg_left hh pi_pos.le]

/-- The gap dominates the integral of the phase defect. -/
theorem Best.gap (h : Best p) (hu : Variation ν (law (smooth p)) u)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν) :
    (∫ t in Ioi 0, defect p ν t) ≤ J ν - J (law (smooth p)) := by
  have hh := h.free_dual hu hn fn
  have ht : 0 ≤ outsideMass u := integral_nonneg_of_ae
    ((hu.exterior_bounds h.1).mono fun _ hx ↦ hx.1)
  linarith [mul_nonneg pi_pos.le ht]

theorem Best.optimal (h : Best p) (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν) :
    J (law (smooth p)) ≤ J ν := by
  obtain ⟨u,hu⟩ := variation_exists hn h.1.smooth_window.at_first fn h.1.smooth_window.finite
  have hi : 0 ≤ ∫ t in Ioi 0, defect p ν t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ defect_nonneg p ν ht)
  exact sub_nonneg.mp (hi.trans (h.gap hu hn fn))

end MathPapers.FiniteBandFourierOptimization
