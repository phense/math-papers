-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Compare
import Mathlib.Tactic

/-!
# Integrating the paired estimate in common coordinates

Every half arc carries the same dt/q at both orders. The quadratic
integrals on either side are bounded by the full mean square.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set MeasureTheory

def energy (N : ℕ) (s : Set ℝ) : ℝ := (N : ℝ) * ∫ x in s, U N x ^ 2

def slice (N : ℕ) (S : ℝ) (i : Index) (f : ℝ → ℝ) : ℝ :=
  (∫ t in Ioc (0 : ℝ) S, f (point N i t)) / i.1

theorem square_integrable (N : ℕ) : IntegrableOn (fun x ↦ U N x ^ 2) (Icc 0 1) := by
  simp only [U,div_pow]
  exact (disc_integrable N 2).div_const _

theorem energy_nonneg (N : ℕ) (s : Set ℝ) : 0 ≤ energy N s :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

theorem energy_le (N : ℕ) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    energy N s ≤ energy N (Icc 0 1) :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_set (square_integrable N)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hs)) (by positivity)

theorem energy_eq {N : ℕ} (hN : 1 ≤ N) :
    energy N (Icc 0 1) = SecondMoment.fareyContL2 N / (N : ℝ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [energy,SecondMoment.fareyContL2,intervalIntegral.integral_of_le zero_le_one]
  simp only [U,div_pow,integral_div,integral_Icc_eq_integral_Ioc]
  field_simp

variable {N : ℕ} {S : ℝ} {i : Index}

theorem Wide.slices (w : Wide N S) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    (N : ℝ) * (∫ x in arcsAt N S, f x) = ∑ i ∈ windowsAt S, slice N S i f := by
  rw [w.frame.window_sum w.gap (hf.mono_set w.frame.arcs_unit)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w.frame.integral_cell hi,intervalIntegral.integral_of_le w.frame.hp.le,slice]

theorem continuous_point (N : ℕ) (i : Index) : Continuous (point N i) := by
  change Continuous (fun t ↦ point N i t)
  by_cases h : i.2.2 = true <;> simp [point,h] <;> fun_prop

theorem Fast.slice_integrable (b : Fast) (w : Wide N S) (hi : i ∈ windowsAt S) (p : ℕ) :
    IntegrableOn (fun t ↦ U N (point N i t) ^ p) (Ioc (0 : ℝ) S) := by
  have hm : Measurable (U N) := (SecondMoment.measurable_fareyDiscrepancy N).div_const _
  have hs : IntegrableOn (fun _ ↦ (4*b.C)^p) (Ioc (0 : ℝ) S) := integrableOn_const (by simp)
  refine hs.mono' ((hm.comp (continuous_point N i).measurable).pow_const p).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (b.uniform w.frame.hn (w.frame.point_unit hi (Ioc_subset_Icc_self ht))) p

theorem Fast.slice_test_integrable (b : Fast) (w : Wide N S) {g : ℝ → ℝ} (hg : UnitTest g)
    (hi : i ∈ windowsAt S) :
    IntegrableOn (fun t ↦ g (point N i t) * U N (point N i t) ^ 4) (Ioc (0 : ℝ) S) := by
  have hm : MapsTo (point N i) (Ioc (0 : ℝ) S) (Icc 0 1) :=
    fun _ ht ↦ w.frame.point_unit hi (Ioc_subset_Icc_self ht)
  have hc := hg.cont.comp (continuous_point N i).continuousOn hm
  refine (b.slice_integrable w hi 4).bdd_mul (c := 1)
    (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hg.size _ (hm ht)

theorem Fast.slice_difference (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {g : ℝ → ℝ} (hg : UnitTest g) (hi : i ∈ windowsAt S) :
    |slice (2*N) S i (fun x ↦ g x * U (2*N) x ^ 4) -
      slice N S i (fun x ↦ g x * U N x ^ 4)| ≤ 2600*b.C^2*(N : ℝ)^(-b.r) *
        (slice (2*N) S i (fun x ↦ U (2*N) x ^ 2) + slice N S i (fun x ↦ U N x ^ 2)) := by
  have h₁ := b.slice_integrable w hi 2
  have h₂ := b.slice_integrable v hi 2
  have j₁ := b.slice_test_integrable w hg hi
  have j₂ := b.slice_test_integrable v hg hi
  simp only [slice,← sub_div,abs_div,Nat.abs_cast,← add_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← integral_sub j₂ j₁, ← integral_add h₂ h₁, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine setIntegral_mono_on (j₂.sub j₁).abs ((h₂.add h₁).const_mul _) measurableSet_Ioc ?_
  exact fun _ ht ↦ b.double_test w v hg hi (Ioc_subset_Icc_self ht)

theorem Fast.arcs_difference (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {g : ℝ → ℝ} (hg : UnitTest g) :
    |mass (2*N) g (arcsAt (2*N) S) - mass N g (arcsAt N S)| ≤
      2600*b.C^2*(N : ℝ)^(-b.r) * (energy (2*N) (Icc 0 1) + energy N (Icc 0 1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (energy_le _ v.frame.arcs_unit) (energy_le _ w.frame.arcs_unit)) (by positivity))
  rw [mass_scaled,mass_scaled,v.slices (weighted_integrable _ hg.cont),
    w.slices (weighted_integrable _ hg.cont),energy,energy,v.slices (square_integrable _),
    w.slices (square_integrable _),← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ hi ↦
    b.slice_difference w v hg hi)

theorem Fast.rest_cost (b : Fast) (w : Wide N S) {g : ℝ → ℝ} (hg : UnitTest g) :
    |mass N g (restAt N S)| ≤ 1400*b.C^2*(N : ℝ)^(-b.r) * energy N (Icc 0 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (energy_le N (s := restAt N S) sdiff_subset) (by positivity))
  rw [mass_scaled,energy,abs_mul,Nat.abs_cast,mul_left_comm,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by positivity)
  refine setIntegral_mono_on ((weighted_integrable N hg.cont).mono_set sdiff_subset).abs
    (((square_integrable N).mono_set sdiff_subset).const_mul _) (measurable_restAt N S) ?_
  intro x hx
  rw [abs_mul,abs_pow,show (4 : ℕ) = 2+2 by decide,pow_add,sq_abs,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_of_le_one_left (sq_nonneg _) (hg.size _ hx.1)).trans (b.outside_square w hx)

theorem Frame.split (w : Frame N S) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    mass N g (Icc 0 1) = mass N g (arcsAt N S) + mass N g (restAt N S) := by
  have he := integral_inter_add_sdiff (measurable_arcsAt N S) (test_integrable N hg)
  rw [inter_eq_right.mpr w.arcs_unit] at he
  rw [mass,mass,mass,restAt,← add_div,he]

theorem Fast.paired_orders (b : Fast) (w : Wide N S) (v : Wide (2*N) S)
    {g : ℝ → ℝ} (hg : UnitTest g) :
    |mass (2*N) g (Icc 0 1) - mass N g (Icc 0 1)| ≤
      4000*b.C^2*(N : ℝ)^(-b.r) * (energy (2*N) (Icc 0 1) + energy N (Icc 0 1)) := by
  have he := b.arcs_difference w v hg
  have h₁ := b.rest_cost w hg
  have h₂ := (b.rest_cost v hg).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.double_power w.frame.hn) (by positivity)) (energy_nonneg _ _))
  rw [v.frame.split hg.cont,w.frame.split hg.cont, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add he ((abs_sub _ _).trans (add_le_add h₂ h₁))).trans_eq
    (by ring))

end FareyFourthMoment
