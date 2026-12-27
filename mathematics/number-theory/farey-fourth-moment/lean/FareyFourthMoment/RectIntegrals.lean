-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PairedFourth
import Mathlib.Tactic

/-!
# Reassembling the paired integrals in their own variables
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set

def bothSlice (n : ℕ) (Q : ℝ) (i : Index) (f : ℝ → ℝ) :=
  (∫ t in Ioc (0 : ℝ) (spanT Q), both n i t f) / (i.1 : ℝ)

variable {n : ℕ} {Q L : ℝ} {i : Index} {g f : ℝ → ℝ}

theorem RangeBound.slices (w : RangeBound n Q L) (hf : IntegrableOn f (Icc 0 1)) :
    (n : ℝ) * (∫ x in rectangles n Q, f x) = ∑ i ∈ windowsAt Q, slice n (spanT Q) i f := by
  rw [rectangles, integral_biUnion_finset (windowsAt Q) (fun i _ ↦ measurable_cellAt n (spanT Q) i)
    w.disjoint (fun i hi ↦ hf.mono_set (w.frame.cell_unit (w.lift_index hi))),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w.frame.integral_cell (w.lift_index hi),
    intervalIntegral.integral_of_le w.frame.hp.le,slice]

theorem RangeBound.both_sum (w : RangeBound n Q L) (hf : IntegrableOn f (Icc 0 1))
    (hs : ∀ i ∈ windowsAt Q, IntegrableOn (fun t ↦ f (point n i t)) (Ioc 0 (spanT Q))) :
    2*((n : ℝ)*(∫ x in rectangles n Q, f x)) = ∑ i ∈ windowsAt Q, bothSlice n Q i f := by
  rw [w.slices hf,two_mul]
  conv_lhs =>
    rhs
    rw [← w.sum_mates (fun i ↦ slice n (spanT Q) i f)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  unfold bothSlice both slice
  rw [integral_add (hs i hi) (hs _ (w.partner hi).1),mate_denom,add_div]

theorem RangeBound.slice_integrable (w : RangeBound n Q L) (hi : i ∈ windowsAt Q) (p : ℕ) :
    IntegrableOn (fun t ↦ U n (point n i t) ^ p) (Ioc (0 : ℝ) (spanT Q)) := by
  have hm : Measurable (U n) := (SecondMoment.measurable_fareyDiscrepancy n).div_const _
  have hs : IntegrableOn (fun _ ↦ (4*L)^p) (Ioc (0 : ℝ) (spanT Q)) := integrableOn_const (by simp)
  refine hs.mono' ((hm.comp (continuous_point n i).measurable).pow_const p).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (w.uniform (w.frame.point_unit (w.lift_index hi) (Ioc_subset_Icc_self ht))) p

theorem RangeBound.slice_density (w : RangeBound n Q L) (hg : UnitTest g) (hi : i ∈ windowsAt Q) :
    IntegrableOn (fun t ↦ density n g (point n i t)) (Ioc (0 : ℝ) (spanT Q)) := by
  have hm : MapsTo (point n i) (Ioc (0 : ℝ) (spanT Q)) (Icc 0 1) :=
    fun _ ht ↦ w.frame.point_unit (w.lift_index hi) (Ioc_subset_Icc_self ht)
  have hc := hg.cont.comp (continuous_point n i).continuousOn hm
  refine (w.slice_integrable hi 4).bdd_mul (c := 1)
    (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hg.size _ (hm ht)

theorem RangeBound.mass_sum (w : RangeBound n Q L) (hg : UnitTest g) :
    2*mass n g (rectangles n Q) = ∑ i ∈ windowsAt Q, bothSlice n Q i (density n g) := by
  rw [mass_scaled]
  exact w.both_sum (weighted_integrable n hg.cont) (fun _ hi ↦ w.slice_density hg hi)

theorem RangeBound.energy_sum (w : RangeBound n Q L) :
    2*energy n (rectangles n Q) = ∑ i ∈ windowsAt Q, bothSlice n Q i (fun x ↦ U n x^2) :=
  w.both_sum (square_integrable n) (fun _ hi ↦ w.slice_integrable hi 2)

theorem both_difference (w : RangeBound n Q L) (v : RangeBound (2*n) Q L)
    (hg : UnitTest g) (hi : i ∈ windowsAt Q) :
    |bothSlice (2*n) Q i (density (2*n) g) - bothSlice n Q i (density n g)| ≤
      714*(L/Q)^2*(bothSlice (2*n) Q i (fun x ↦ U (2*n) x^2) +
        bothSlice n Q i (fun x ↦ U n x^2)) := by
  have h₁ := (w.slice_integrable hi 2).add (w.slice_integrable (w.partner hi).1 2)
  have h₂ := (v.slice_integrable hi 2).add (v.slice_integrable (v.partner hi).1 2)
  have j₁ := (w.slice_density hg hi).add (w.slice_density hg (w.partner hi).1)
  have j₂ := (v.slice_density hg hi).add (v.slice_density hg (v.partner hi).1)
  simp only [bothSlice,both,← sub_div,abs_div,Nat.abs_cast,← add_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  erw [← integral_sub j₂ j₁, ← integral_add h₂ h₁, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine setIntegral_mono_on (j₂.sub j₁).abs ((h₂.add h₁).const_mul _) measurableSet_Ioc ?_
  exact fun _ ht ↦ paired_test w v hg hi (Ioc_subset_Icc_self ht)

end FareyFourthMoment
