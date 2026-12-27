-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixDilation
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# The rectangle for the bounded coefficient estimate

Use the analytic reciprocal through the point one. Only the right edge
uses an absolutely convergent Dirichlet series.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Set

structure Box (σ c T : ℝ) : Prop where
  left : 1/2 < σ
  unit : σ ≤ 1
  right : 1 < c
  upper : c ≤ 2
  high : 2 ≤ T
  nonzero : ∀ z : ℂ, σ ≤ z.re → z.re ≤ c → riemannZeta₁ z ≠ 0

def rect (σ c T : ℝ) := uIcc σ c ×ℂ uIcc (-T) T

variable {σ c T u v y : ℝ} {z : ℂ}

theorem Box.width (w : Box σ c T) : σ ≤ c := w.unit.trans w.right.le
theorem Box.pos (w : Box σ c T) : 0 < T := by linarith [w.high]

theorem Box.mem (w : Box σ c T) :
    z ∈ rect σ c T ↔ z.re ∈ Icc σ c ∧ z.im ∈ Icc (-T) T := by
  unfold rect
  rw [uIcc_of_le w.width,uIcc_of_le (by linarith [w.pos] : -T ≤ T)]
  rfl

theorem Box.contains (w : Box σ c T) (hu : u ∈ Icc σ c) (hv : v ∈ Icc (-T) T) :
    line u v ∈ rect σ c T := w.mem.mpr (by simp [hu,hv])

theorem Box.factor_diff (w : Box σ c T) (hy : 0 < y) :
    DifferentiableOn ℂ (factor y) (rect σ c T) := by
  intro z hz
  have hs := (w.mem.mp hz).1
  have hz0 : z ≠ 0 := by
    intro he
    have := hs.1
    rw [he,Complex.zero_re] at this
    linarith [w.left]
  have hu := w.nonzero z hs.1 hs.2
  have hh : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  exact (((differentiableAt_id.sub_const 1).mul
    (differentiable_riemannZeta₁.differentiableAt.inv hu)).mul
    ((differentiableAt_id.const_cpow (Or.inl hh)).div
      differentiableAt_id hz0)).differentiableWithinAt

theorem Box.integrand_diff (w : Box σ c T) (hy : 0 < y) (a : ℕ → ℝ) (N : ℕ) :
    DifferentiableOn ℂ (integrand a N y) (rect σ c T) :=
  (poly_diff a N).differentiableOn.mul (w.factor_diff hy)

theorem Box.right_cont (w : Box σ c T) (hy : 0 < y) :
    ContinuousOn (fun t ↦ factor y (line c t)) (uIcc (-T) T) := by
  refine (w.factor_diff hy).continuousOn.comp
    (show Continuous (line c) by unfold line; fun_prop).continuousOn ?_
  intro t ht
  rw [uIcc_of_le (by linarith [w.pos] : -T ≤ T)] at ht
  exact w.contains ⟨w.width,le_rfl⟩ ht

theorem Box.axis_bound (w : Box σ c T) (hz : z ∈ rect σ c T) :
    ‖z‖⁻¹ ≤ 3 / (1 + |z.im|) := by
  have hx : 1/2 ≤ ‖z‖ := w.left.le.trans ((w.mem.mp hz).1.1.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm z)))
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < ‖z‖) (by positivity)]
  linarith [Complex.abs_im_le_norm z]

def vertical (G : ℂ → ℂ) (u T : ℝ) :=
  ∫ t in -T..T, G (line u t)

def normalized (G : ℂ → ℂ) (u T : ℝ) :=
  ((2*Real.pi : ℝ) : ℂ)⁻¹ * vertical G u T

theorem norm_normalized (G : ℂ → ℂ) (u T : ℝ) :
    ‖normalized G u T‖ ≤ ‖vertical G u T‖ := by
  rw [normalized,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))

end FareyFourthMoment.Prefix
