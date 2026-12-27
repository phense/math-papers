-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Action. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Potential

/-!
# The auxiliary minimization and its variational inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- The factor 2π is not divided out in this auxiliary objective. -/
def action (p : ℝ → ℝ) : ℝ := ∫ t, energy (hat p t)

def Best (p : ℝ → ℝ) : Prop := Window p ∧ ∀ q, Window q → action p ≤ action q

def blend (p q : ℝ → ℝ) (r : ℝ) (x : ℝ) := (1-r) * p x + r * q x

variable {p q : ℝ → ℝ} {r : ℝ}

theorem Window.blend (hp : Window p) (hq : Window q) (hr : r ∈ Icc (0 : ℝ) 1) :
    Window (FiniteBandFourierOptimization.blend p q r) := by
  refine ⟨⟨(hp.l1.const_mul _).add (hq.l1.const_mul _),
    (hp.l2.const_mul _).add (hq.l2.const_mul _)⟩, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (hp.nn x)) (mul_nonneg hr.1 (hq.nn x))
  · intro x hx
    simp [FiniteBandFourierOptimization.blend, hp.off x hx, hq.off x hx]
  · unfold FiniteBandFourierOptimization.blend
    rw [integral_add (hp.l1.const_mul _) (hq.l1.const_mul _), integral_const_mul,
      integral_const_mul, hp.mass, hq.mass]
    ring

theorem hat_blend (hp : Both p) (hq : Both q) (r t : ℝ) :
    hat (blend p q r) t = (1-(r : ℂ)) * hat p t + r * hat q t := by
  have he (x : ℝ) : wave t x * (blend p q r x : ℂ) =
      (1-(r : ℂ)) * (wave t x * p x) + (r : ℂ) * (wave t x * q x) := by
    unfold blend; push_cast; ring
  simp only [hat, he]
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_add ((integrable_wave_mul hp.l1.ofReal t).const_mul _)
    ((integrable_wave_mul hq.l1.ofReal t).const_mul _)

theorem action_le (hp : Both p) :
    action p ≤ 2*π * ∫ x, p x^2 := by
  rw [← hp.plancherel]
  exact integral_mono hp.energy_integrable hp.hat_two.norm.integrable_sq (fun t ↦ energy_le _)

theorem Window.strong_coercivity (hp : Window p) :
    2*π * (∫ x, p x^2) ≤ 4 * action p := by
  have hh := (Causal.of_window hp).bounds.reserve
  rw [hp.plancherel] at hh
  change 2*π * (∫ x, p x^2) / 4 ≤ action p at hh
  linarith only [hh]

theorem Window.price_range (hp : Window p) :
    2 * action p ≤ 2*π * level p ∧ 2*π * level p ≤ 3 * action p := by
  have he := (Causal.of_window hp).bounds
  rw [← hp.level_eq]
  exact ⟨he.low,he.high⟩

theorem Window.coercive (hp : Window p) :
    2*π * (∫ x, p x^2) ≤ 8 * action p := by
  have hh : 0 ≤ action p := integral_nonneg fun _ ↦ energy_nonneg _
  linarith only [hh,hp.strong_coercivity]

private theorem aux_convex (z w : ℂ) (hr : r ∈ Icc (0 : ℝ) 1) :
    energy ((1-(r : ℂ))*z + r*w) ≤ (1-r)*energy z + r*energy w := by
  have hi := norm_add_le (((1-r : ℝ) : ℂ)*(1-z)) ((r : ℂ)*(1-w))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg hr.1] at hi
  have he : 1-((1-(r : ℂ))*z+r*w) = ((1-r : ℝ) : ℂ)*(1-z)+(r : ℂ)*(1-w) := by
    push_cast; ring
  unfold energy
  rw [he, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  linarith

theorem action_convex (hp : Window p) (hq : Window q) (hr : r ∈ Icc (0 : ℝ) 1) :
    action (blend p q r) ≤ (1-r)*action p + r*action q := by
  unfold action
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hp.energy_integrable.const_mul _) (hq.energy_integrable.const_mul _)]
  refine integral_mono (hp.blend hq hr).energy_integrable
    ((hp.energy_integrable.const_mul _).add (hq.energy_integrable.const_mul _)) (fun t ↦ ?_)
  rw [hat_blend hp.toBoth hq.toBoth]
  exact aux_convex _ _ hr

theorem slopes_tend (hp : Window p) (hq : Window q) {v : ℝ → ℝ} (hv : Both v) :
    Tendsto (fun r : ℝ ↦ ∫ t, slope (hat (blend p q r) t) (hat v t)) (𝓝[>] 0)
      (𝓝 (∫ t, slope (hat p t) (hat v t))) := by
  let bound (t : ℝ) := 2 * ((‖hat p t‖ + ‖hat q t‖)*‖hat v t‖)
  have hi : Integrable bound :=
    ((hp.hat_two.norm.add hq.hat_two.norm).integrable_mul hv.hat_two.norm).const_mul 2
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hi ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    exact ((hp.blend hq ⟨hr.1.le, hr.2⟩).slope_integrable hv).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    refine ae_of_all _ fun t ↦ ?_
    have hb : ‖hat (blend p q r) t‖ ≤ ‖hat p t‖ + ‖hat q t‖ := by
      rw [hat_blend hp.toBoth hq.toBoth]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1.le)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    rw [Real.norm_eq_abs]
    refine (slope_bound _ _).trans ?_
    unfold bound
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
  · filter_upwards [ae_ne_zero] with t ht
    have hh : Tendsto (fun r : ℝ ↦ hat (blend p q r) t) (𝓝[>] 0) (𝓝 (hat p t)) := by
      simp only [hat_blend hp.toBoth hq.toBoth]
      have hc : Continuous (fun r : ℝ ↦ (1-(r : ℂ))*hat p t + r * hat q t) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ))
    have hh' := (continuousAt_phase (hp.hat_ne_one ht)).tendsto.comp hh
    unfold slope
    exact (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds.sub hh').mul_const (conj (hat v t)))

theorem Best.variational (h : Best p) (hq : Window q) :
    level p ≤ ∫ x, potential p x * q x := by
  have hp := h.1
  have hv := hq.toBoth.sub hp.toBoth
  have hi : 0 ≤ ∫ t, slope (hat p t) (hat (q-p) t) := by
    refine ge_of_tendsto (slopes_tend hp hq hv) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    let s := blend p q r
    have hs : Window s := hp.blend hq ⟨hr.1.le,hr.2⟩
    have he (t : ℝ) : -r * slope (hat s t) (hat (q-p) t) ≤
        energy (hat p t) - energy (hat s t) := by
      refine le_trans (le_of_eq ?_) (slope_le (hat s t) (hat p t))
      rw [hat_sub hq.l1 hp.l1]
      have hu : hat p t - hat s t = ((-r : ℝ) : ℂ) * (hat q t - hat p t) := by
        unfold s; rw [hat_blend hp.toBoth hq.toBoth]; push_cast; ring
      rw [hu]
      simp only [slope, map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
      congr 1; ring
    have hu := integral_mono ((hs.slope_integrable hv).const_mul (-r))
      (hp.energy_integrable.sub hs.energy_integrable) he
    simp only [Pi.sub_apply, integral_const_mul, integral_sub hp.energy_integrable
      hs.energy_integrable] at hu
    change -r * _ ≤ action p - action s at hu
    have hh := h.2 s hs
    change 0 ≤ ∫ t, slope (hat s t) (hat (q-p) t)
    apply nonneg_of_mul_nonneg_right _ hr.1
    linarith
  have hl (x : ℝ) (hx : x ≤ 0) : (q-p) x = 0 := by
    have hn : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx.not_gt h.1
    simp [hq.off x hn, hp.off x hn]
  rw [hp.pair hv hl] at hi
  simp only [Pi.sub_apply, mul_sub, integral_sub (hp.potential_integrable hq.toBoth)
    (hp.potential_integrable hp.toBoth)] at hi
  rw [← mul_sub] at hi
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hi (by positivity : 0 < 2*π))

end MathPapers.FiniteBandFourierOptimization
