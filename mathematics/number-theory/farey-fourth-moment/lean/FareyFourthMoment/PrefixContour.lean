-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixPerron
import Mathlib.Tactic

/-!
# Moving the polynomial Perron integral to the left edge
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Set

variable {σ c T H Z y B : ℝ} {a : ℕ → ℝ} {N : ℕ}

theorem Box.shift {G : ℂ → ℂ} (w : Box σ c T)
    (hg : DifferentiableOn ℂ G (rect σ c T)) (hh : 0 ≤ H)
    (hb : ∀ u ∈ Icc σ c, ∀ t : ℝ, |t| = T → ‖G (line u t)‖ ≤ H) :
    ‖normalized G c T‖ ≤ ‖vertical G σ T‖ + 4*H := by
  let hor (t : ℝ) := ∫ u in σ..c, G (line u t)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ⟨σ,-T⟩ ⟨c,T⟩ hg
  simp only [smul_eq_mul] at he
  change hor (-T) - hor T + Complex.I * vertical G c T -
    Complex.I * vertical G σ T = 0 at he
  have mid : Complex.I*vertical G c T =
      Complex.I*vertical G σ T + (hor T-hor (-T)) := by linear_combination he
  have edge (t : ℝ) (ht : |t| = T) : ‖hor t‖ ≤ H * 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := H) (a := σ) (b := c) (f := fun u ↦ G (line u t)) ?_).trans ?_
    · intro u hu
      rw [uIoc_of_le w.width] at hu
      exact hb u ⟨hu.1.le,hu.2⟩ t ht
    · rw [abs_of_nonneg (sub_nonneg.mpr w.width)]
      exact mul_le_mul_of_nonneg_left (by linarith [w.left,w.upper]) hh
  refine (norm_normalized _ _ _).trans ?_
  rw [← one_mul ‖vertical G c T‖,← Complex.norm_I, ← norm_mul,mid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add le_rfl ((norm_sub_le _ _).trans (by
    linarith [edge T (abs_of_pos w.pos), edge (-T) (by rw [abs_neg,abs_of_pos w.pos])]))

theorem norm_integrand (hy : 0 < y) (a : ℕ → ℝ) (N : ℕ) (u t : ℝ) :
    ‖integrand a N y (line u t)‖ =
      ‖poly a N (line u t)‖ * (‖reciprocal (line u t)‖ * (y^u * ‖line u t‖⁻¹)) := by
  simp only [integrand,factor,norm_mul,div_eq_mul_inv,norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos hy,line_re]

theorem Box.left_bound (w : Box σ c T) (hy : 0 < y) (hz : 0 ≤ Z)
    (hZ : ∀ z ∈ rect σ c T, ‖reciprocal z‖ ≤ Z) (a : ℕ → ℝ) (N : ℕ) :
    ‖vertical (integrand a N y) σ T‖ ≤ 3*Z*y^σ*cost a N σ T := by
  have hd : ContinuousOn (fun t ↦ integrand a N y (line σ t)) (Icc (-T) T) :=
    (w.integrand_diff hy a N).continuousOn.comp
      (show Continuous (line σ) by unfold line; fun_prop).continuousOn
      fun _ ht ↦ w.contains ⟨le_rfl,w.width⟩ ht
  have ht : -T ≤ T := by linarith [w.pos]
  unfold vertical cost
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (hd.norm.integrableOn_Icc) ((continuous_weighted a N σ).integrableOn_Icc.const_mul _)
      measurableSet_Icc ?_)
  intro t h
  have hm := w.contains (show σ ∈ Icc σ c from ⟨le_rfl,w.width⟩) h
  have ha := w.axis_bound hm
  rw [line_im] at ha
  rw [norm_integrand hy,weighted]
  calc
    _ ≤ ‖poly a N (line σ t)‖ * (Z * (y^σ * (3/(1+|t|)))) := by
          gcongr
          exact hZ _ hm
    _ = _ := by ring

theorem Box.horizontal (w : Box σ c T) (hy : 1 ≤ y) (hz : 0 ≤ Z)
    (hZ : ∀ z ∈ rect σ c T, ‖reciprocal z‖ ≤ Z) (b : Bound a N B)
    (u : ℝ) (hu : u ∈ Icc σ c) (t : ℝ) (ht : |t| = T) :
    ‖integrand a N y (line u t)‖ ≤ N*Z*y^c/T := by
  have hp := zero_lt_one.trans_le hy
  have hm := w.contains hu (show t ∈ Icc (-T) T from abs_le.mp ht.le)
  have hn : T ≤ ‖line u t‖ := by simpa [ht] using Complex.abs_im_le_norm (line u t)
  have ha := inv_anti₀ w.pos hn
  have hb := b.poly_le (z := line u t) (by rw [line_re]; linarith [hu.1,w.left])
  have hc := Real.rpow_le_rpow_of_exponent_le hy hu.2
  rw [norm_integrand hp]
  calc
    _ ≤ (N:ℝ) * (Z * (y^c * T⁻¹)) := by
      have := w.pos
      gcongr
      exact hZ _ hm
    _ = _ := by ring

theorem Box.contour (w : Box σ c T) (hy : 1 ≤ y) (hz : 0 ≤ Z)
    (hZ : ∀ z ∈ rect σ c T, ‖reciprocal z‖ ≤ Z) (b : Bound a N B) :
    ‖normalized (integrand a N y) c T‖ ≤
      3*Z*y^σ*cost a N σ T + 4*(N*Z*y^c/T) := by
  have hp := zero_lt_one.trans_le hy
  have := w.pos
  exact (w.shift (w.integrand_diff hp a N) (by positivity : 0 ≤ N*Z*y^c/T)
    (w.horizontal hy hz hZ b)).trans (add_le_add (w.left_bound hp hz hZ a N) le_rfl)

end FareyFourthMoment.Prefix
