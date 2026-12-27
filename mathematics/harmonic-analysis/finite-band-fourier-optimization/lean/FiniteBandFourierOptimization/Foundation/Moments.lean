-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Moments. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Density
public import FiniteBandFourierOptimization.Foundation.Cubic

/-!
# Why the cubic corrections do not change the required inverse transform
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

variable {F G : ℝ → ℂ} {p : ℝ → ℝ}

theorem back_conj (F : ℝ → ℂ) (x : ℝ) :
    back (fun t ↦ conj (F t)) x = back F (-x) := by
  unfold back
  conv_rhs => arg 1; rw [← Complex.conj_re, ← integral_conj]
  simp only [map_mul, wave_conj, neg_neg, ← wave_flip]

theorem back_add (hF : Integrable F) (hG : Integrable G) (x : ℝ) :
    back (fun t ↦ F t + G t) x = back F x + back G x := by
  simp only [back, mul_add]
  rw [integral_add (inverse_integrable hF x) (inverse_integrable hG x), Complex.add_re, add_div]

theorem back_smul (F : ℝ → ℂ) (a x : ℝ) :
    back (fun t ↦ a • F t) x = a * back F x := by
  simp only [back, mul_smul_comm, integral_smul]
  rw [Complex.real_smul, Complex.re_ofReal_mul, mul_div_assoc]

theorem Window.square_integrable (hp : Window p) :
    Integrable (fun t ↦ hat p t ^ 2) := by
  simp only [sq]
  exact hp.hat_two.integrable_mul hp.hat_two

theorem Window.cube_integrable (hp : Window p) :
    Integrable (fun t ↦ hat p t ^ 3) := by
  have := hp.prob
  simpa only [one_mul, hp.char, ← pow_succ', mul_one] using
    integrable_char_mul (σ := law p) hp.square_integrable 1

theorem Window.square_left (hp : Window p) {x : ℝ} (hx : x ≤ 0) :
    back (fun t ↦ hat p t^2) x = 0 := by
  unfold back
  simp only [sq, hp.hat_convolution hp.toBoth]
  have he : (∫ y, p y * p (x-y)) = 0 := by
    have hh (y : ℝ) : p y * p (x-y) = 0 := by
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · rw [hp.off (x-y) (fun h ↦ (sub_nonpos.mpr (hx.trans hy.1.le)).not_gt h.1), mul_zero]
      · rw [hp.off y hy, zero_mul]
    simp only [hh, integral_zero]
  rw [he]; simp

theorem Window.cube_left (hp : Window p) {x : ℝ} (hx : x ≤ 0) :
    back (fun t ↦ hat p t^3) x = 0 := by
  have := hp.prob
  have hh := back_char_mul (σ := law p) hp.square_integrable 1 x
  simp only [one_mul, hp.char, ← pow_succ'] at hh
  rw [hh]
  exact integral_eq_zero_of_ae (hp.support.mono fun y hy ↦
    hp.square_left (sub_nonpos.mpr (hx.trans hy.1.le)))

private theorem vanish (hp : Window p) (a b : ℝ) :
    let F (t : ℝ) := a • hat p t ^ 2 + b • hat p t ^ 3
    Integrable F ∧ ∀ x ≤ 0, back F x = 0 := by
  have h2 : Integrable (fun t ↦ a • hat p t ^ 2) := hp.square_integrable.smul a
  have h3 : Integrable (fun t ↦ b • hat p t ^ 3) := hp.cube_integrable.smul b
  refine ⟨h2.add h3, fun x hx ↦ ?_⟩
  rw [back_add h2 h3]
  simp only [back_smul, hp.square_left hx, hp.cube_left hx, mul_zero, add_zero]

theorem Window.correction (hp : Window p) :
    Integrable (fun t ↦ conj (Cubic.correction (hat p t))) ∧
    ∀ x ≥ 0, back (fun t ↦ conj (Cubic.correction (hat p t))) x = 0 := by
  have he : (fun t ↦ Cubic.correction (hat p t)) =
      (fun t ↦ (6/28 : ℝ) • hat p t^2 + (4/28 : ℝ) • hat p t^3) := by
    funext t; simp only [Cubic.correction, Complex.real_smul]; push_cast; ring
  have hh : Integrable (fun t ↦ Cubic.correction (hat p t)) ∧
      ∀ x ≤ 0, back (fun t ↦ Cubic.correction (hat p t)) x = 0 := by
    rw [he]; exact vanish hp _ _
  have hi : Integrable (fun t ↦ conj (Cubic.correction (hat p t))) := by
    have hc := continuous_hat hp.l1
    exact hh.1.mono (by unfold Cubic.correction; fun_prop) (ae_of_all _ fun _ ↦ by simp)
  refine ⟨hi, fun x hx ↦ ?_⟩
  rw [back_conj]
  exact hh.2 _ (neg_nonpos.mpr hx)

theorem Window.credit (hp : Window p) :
    Integrable (fun t ↦ Cubic.credit (hat p t)) ∧
      (∫ t, (Cubic.credit (hat p t)).re) = 0 := by
  have he : (fun t ↦ Cubic.credit (hat p t)) =
      (fun t ↦ (13/28 : ℝ) • hat p t^2 + (8/28 : ℝ) • hat p t^3) := by
    funext t; simp only [Cubic.credit, Complex.real_smul]; push_cast; ring
  have hh : Integrable (fun t ↦ Cubic.credit (hat p t)) ∧
      ∀ x ≤ 0, back (fun t ↦ Cubic.credit (hat p t)) x = 0 := by
    rw [he]; exact vanish hp _ _
  refine ⟨hh.1, ?_⟩
  rw [← back_zero hh.1, hh.2 _ le_rfl, mul_zero]

end MathPapers.FiniteBandFourierOptimization
