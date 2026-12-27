-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Potential. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.RayInput

/-!
# Global bounds from the root and cubic corrections
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

def errorTerm (p : ℝ → ℝ) (t : ℝ) : ℂ :=
  Cubic.remainder (hat p t) (phase (hat p t))

def rest (p : ℝ → ℝ) := back (errorTerm p)

/-- The formula on positive x, with an arbitrary extension on negative x. -/
def potential (p : ℝ → ℝ) (x : ℝ) := p x / 2 + rest p x

def level (p : ℝ → ℝ) := ∫ x, potential p x * p x

variable {p v : ℝ → ℝ}

theorem Window.pointwise (hp : Window p) (t : ℝ) :
    ‖errorTerm p t + conj (Cubic.correction (hat p t))‖ + ‖hat p t‖^2 / 140 ≤
      slope (hat p t) (hat p t) + (Cubic.credit (hat p t)).re :=
  Cubic.majorant (hp.hat_le t) (phase_norm _) (phase_mul _) (phase_re (hp.hat_le t))

theorem Window.error_integrable (hp : Window p) : Integrable (errorTerm p) :=
  (Causal.of_window hp).input.integrable_residue

theorem Window.rest_continuous (hp : Window p) : Continuous (rest p) :=
  continuous_back hp.error_integrable

theorem Window.potential_integrable (hp : Window p) (hv : Both v) :
    Integrable (fun x ↦ potential p x * v x) := by
  have hh : Integrable (fun x ↦ p x * v x) := hp.l2.integrable_mul hv.l2
  have hr : Integrable (fun x ↦ rest p x * v x) := integrable_back_mul hp.error_integrable hv.l1
  refine ((hh.div_const 2).add hr).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, potential]
  ring

theorem Window.convolution_zero (hp : Window p) (hv : Both v) (hl : ∀ x ≤ 0, v x = 0) :
    (∫ t, (hat p t * hat v t).re) = 0 := by
  have hi : Integrable (fun t ↦ hat p t * hat v t) := hp.hat_two.integrable_mul hv.hat_two
  rw [show (∫ t, (hat p t * hat v t).re) = (∫ t, hat p t * hat v t).re from integral_re hi]
  have h := hp.hat_convolution hv 0
  have he (y : ℝ) : p y * v (0-y) = 0 := by
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [hl _ (sub_nonpos.mpr hy.1.le), mul_zero]
    · rw [hp.off y hy, zero_mul]
  simp only [wave_zero, one_mul, he, integral_zero, Complex.ofReal_zero, mul_zero] at h
  rw [h]; rfl

theorem Window.pair_whole (hp : Window p) (hv : Both v) :
    (∫ t, slope (hat p t) (hat v t)) + (∫ t, (hat p t * hat v t).re)/2 =
      2*π * ∫ x, potential p x * v x := by
  have ha : Integrable (fun t ↦ (hat p t * conj (hat v t)).re) :=
    (hp.hat_product hv).re
  have hb : Integrable (fun t ↦ (hat p t * hat v t).re) :=
    (show Integrable (fun t ↦ hat p t * hat v t) from
      hp.hat_two.integrable_mul hv.hat_two).re
  have hc : Integrable (fun t ↦ (conj (errorTerm p t) * hat v t).re) := by
    have hh : Integrable (fun t ↦ conj (errorTerm p t)) := by
      have hm := continuous_hat hp.l1
      exact hp.error_integrable.mono
        (by apply Measurable.aestronglyMeasurable; unfold errorTerm Cubic.remainder; fun_prop)
        (ae_of_all _ fun _ ↦ by simp)
    exact (hh.mul_bdd (continuous_hat hv.l1).aestronglyMeasurable
      (ae_of_all _ (hat_bound v))).re
  have he (t : ℝ) : slope (hat p t) (hat v t) =
      ((hat p t * conj (hat v t)).re - (hat p t * hat v t).re)/2 +
      (conj (errorTerm p t) * hat v t).re := by
    simp only [slope, errorTerm, Cubic.remainder, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have hi : Integrable (fun x ↦ p x * v x) := hp.l2.integrable_mul hv.l2
  have hr : Integrable (fun x ↦ rest p x * v x) := integrable_back_mul hp.error_integrable hv.l1
  have he' (x : ℝ) : potential p x * v x = (p x * v x)/2 + rest p x * v x := by
    unfold potential; ring
  simp only [he, he']
  have hab : Integrable (fun t ↦ ((hat p t * conj (hat v t)).re - (hat p t * hat v t).re)/2) :=
    (ha.sub hb).div_const 2
  rw [integral_add hab hc, integral_div, integral_sub ha hb,
    hp.parseval_real hv, hat_pair hp.error_integrable hv.l1,
    integral_add (hi.div_const 2) hr, integral_div]
  unfold rest
  ring

theorem Window.pair (hp : Window p) (hv : Both v) (hl : ∀ x ≤ 0, v x = 0) :
    (∫ t, slope (hat p t) (hat v t)) = 2*π * ∫ x, potential p x * v x := by
  simpa only [hp.convolution_zero hv hl,zero_div,add_zero] using hp.pair_whole hv

theorem Window.level_eq (hp : Window p) :
    (∫ t, slope (hat p t) (hat p t)) = 2*π * level p :=
  hp.pair hp.toBoth (fun x hx ↦ hp.off x (fun h ↦ hx.not_gt h.1))

theorem Window.corrected_majorant (hp : Window p) (x : ℝ) :
    |rest p x + back (fun t ↦ conj (Cubic.correction (hat p t))) x| +
       (∫ y, p y ^ 2) / 140 ≤ level p := by
  let G (t : ℝ) := conj (Cubic.correction (hat p t))
  have hg : Integrable G := hp.correction.1
  have hw := hp.error_integrable
  have h1 : Integrable (fun t ↦ ‖errorTerm p t + G t‖) := (hw.add hg).norm
  have h2 := hp.hat_two.norm.integrable_sq.div_const 140
  have h3 := hp.slope_integrable hp.toBoth
  have h4 : Integrable (fun t ↦ (Cubic.credit (hat p t)).re) := hp.credit.1.re
  have h := integral_mono (h1.add h2) (h3.add h4) hp.pointwise
  simp only [Pi.add_apply, integral_add h1 h2, integral_add h3 h4, integral_div,
    hp.plancherel, hp.level_eq, hp.credit.2, add_zero] at h
  have hh := back_bound (fun t ↦ errorTerm p t + G t) x
  rw [back_add hw hg,le_div_iff₀ (by positivity : 0 < 2*π)] at hh
  unfold rest
  unfold G at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [h, hh]

theorem Window.rest_minorant (hp : Window p) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y, p y * p (x-y))/8 + (∫ y, p y * p (y-x))/4 ≤ rest p x :=
  (Causal.of_window hp).minorant hx

theorem Window.rest_nonneg (hp : Window p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rest p x := by
  refine le_trans (add_nonneg (div_nonneg ?_ (by norm_num)) (div_nonneg ?_ (by norm_num)))
    (hp.rest_minorant hx)
  all_goals exact integral_nonneg fun _ ↦ mul_nonneg (hp.nn _) (hp.nn _)

/-- The root argument gives a stronger estimate on both sides. -/
theorem Window.ray_margin (hp : Window p) (x : ℝ) :
    rest p x + (∫ y, p y ^ 2) / 40 ≤ level p := by
  have he := (Causal.of_window hp).bounds
  have hl := he.reserve
  have hu := he.upper x
  rw [hp.plancherel] at hl
  change 2*π * rest p x + Causal.total (hat p)/10 ≤ ∫ t, slope (hat p t) (hat p t) at hu
  rw [hp.level_eq] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
  linarith only [hu,hl]

/-- The same strict margin holds on the contact interval and on the entire
exterior. Only nonnegativity, mass and support of the input are assumed. -/
theorem Window.majorant (hp : Window p) {x : ℝ} (hx : 0 ≤ x) :
    |rest p x| + (∫ y, p y ^ 2) / 140 ≤ level p := by
  rw [abs_of_nonneg (hp.rest_nonneg hx)]
  linarith only [hp.ray_margin x,integral_nonneg (μ:=volume) (fun y ↦ sq_nonneg (p y))]

theorem Window.square_ge_one (hp : Window p) : 1 ≤ ∫ y, p y ^ 2 := by
  have ha := hp.l2.integrable_sq
  have hb := flat_window.l2.integrable_sq
  have he (x : ℝ) : flat x ^ 2 = flat x := by simp [flat, Set.indicator]
  have h := integral_mono (hp.l1.const_mul 2) (ha.add hb) (fun x ↦ show
      2 * p x ≤ p x ^ 2 + flat x ^ 2 from by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [flat, indicator_of_mem hx]
      nlinarith [sq_nonneg (p x - 1)]
    · rw [hp.off x hx]; nlinarith [sq_nonneg (flat x)])
  simp only [Pi.add_apply, integral_const_mul, hp.mass, integral_add ha hb] at h
  simp only [he, flat_window.mass] at h
  linarith

theorem Window.margin (hp : Window p) {x : ℝ} (hx : 0 ≤ x) :
    rest p x + 1/140 ≤ level p := by
  linarith [hp.majorant hx, hp.square_ge_one, le_abs_self (rest p x)]

end MathPapers.FiniteBandFourierOptimization
