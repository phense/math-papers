-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.RectIntegrals
import Mathlib.Tactic

/-!
# The two-order estimate with finite Mertens and energy inputs
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set

variable {n : ℕ} {Q L : ℝ} {g : ℝ → ℝ}

theorem rectangles_difference (w : RangeBound n Q L) (v : RangeBound (2*n) Q L)
    (hg : UnitTest g) :
    |mass (2*n) g (rectangles (2*n) Q) - mass n g (rectangles n Q)| ≤
      714*(L/Q)^2*(energy (2*n) (Icc 0 1) + energy n (Icc 0 1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (energy_le _ v.rectangles_unit) (energy_le _ w.rectangles_unit)) (by positivity))
  have he : |2*mass (2*n) g (rectangles (2*n) Q) - 2*mass n g (rectangles n Q)| ≤
      714*(L/Q)^2*(2*energy (2*n) (rectangles (2*n) Q) + 2*energy n (rectangles n Q)) := by
    rw [v.mass_sum hg,w.mass_sum hg,v.energy_sum,w.energy_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hi ↦
      both_difference w v hg hi)
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  linarith only [he]

theorem RangeBound.exterior_cost (w : RangeBound n Q L) (hg : UnitTest g) :
    |mass n g (outer n Q)| ≤ 196*(L/Q)^2 * energy n (Icc 0 1) := by
  have hm : MeasurableSet (outer n Q) := measurableSet_Icc.diff (measurable_rectangles n Q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (energy_le n (s := outer n Q) sdiff_subset) (by positivity))
  rw [mass_scaled,energy,abs_mul,Nat.abs_cast,mul_left_comm,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by positivity)
  refine setIntegral_mono_on ((weighted_integrable n hg.cont).mono_set sdiff_subset).abs
    (((square_integrable n).mono_set sdiff_subset).const_mul _) hm ?_
  intro x hx
  have he := pow_le_pow_left₀ (abs_nonneg _) (w.outer_height hx) 2
  rw [sq_abs] at he
  rw [abs_mul,abs_pow,show (4 : ℕ) = 2+2 by decide,pow_add,sq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_of_le_one_left (sq_nonneg _) (hg.size _ hx.1)).trans (he.trans_eq (by ring))

theorem RangeBound.split_rectangles (w : RangeBound n Q L) (hg : UnitTest g) :
    mass n g (Icc 0 1) = mass n g (rectangles n Q) + mass n g (outer n Q) := by
  have he := integral_inter_add_sdiff (measurable_rectangles n Q) (test_integrable n hg.cont)
  rw [inter_eq_right.mpr w.rectangles_unit] at he
  rw [mass,mass,mass,outer,← add_div,he]

theorem paired_difference (w : RangeBound n Q L) (v : RangeBound (2*n) Q L)
    (hg : UnitTest g) :
    |mass (2*n) g (Icc 0 1) - mass n g (Icc 0 1)| ≤
      910*(L/Q)^2*(energy (2*n) (Icc 0 1) + energy n (Icc 0 1)) := by
  have he := rectangles_difference w v hg
  rw [v.split_rectangles hg,w.split_rectangles hg,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add he ((abs_sub _ _).trans
    (add_le_add (v.exterior_cost hg) (w.exterior_cost hg)))).trans_eq (by ring))

end FareyFourthMoment
