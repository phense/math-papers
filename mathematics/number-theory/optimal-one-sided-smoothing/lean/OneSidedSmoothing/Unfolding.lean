module

public import OneSidedSmoothing.Ordinate
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The zero sum as an integral on a fixed half-line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {x : ℝ}

theorem unfolding_strict : StrictMonoOn unfolding (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx ↦
    (unfolding_deriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro y hy
  rw [(unfolding_deriv (zero_lt_one.trans hy)).deriv]
  exact log_pos hy

theorem unfolding_range : unfolding '' (Ici 1) = Ici 0 := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx ↦ unfolding_nonneg hx) ?_
  intro y hy
  change 0 ≤ y at hy
  let b := y + exp 2
  have hb : 1 ≤ b := by
    unfold b
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have he : 2 ≤ log b := by
    simpa using log_le_log (exp_pos 2) (show exp 2 ≤ b from le_add_of_nonneg_left hy)
  have hc : ContinuousOn unfolding (Icc 1 b) :=
    fun x hx ↦ (unfolding_deriv (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
  have hm : y ∈ Icc (unfolding 1) (unfolding b) := by
    refine ⟨by simpa [unfolding] using hy,?_⟩
    have hl := mul_le_mul_of_nonneg_left he (zero_le_one.trans hb)
    have hh : y ≤ b := le_add_of_nonneg_right (exp_pos _).le
    unfold unfolding
    linarith
  exact image_mono Icc_subset_Ici_self (intermediate_value_Icc hb hc hm)

theorem unfolding_integral (g : ℝ → ℝ) :
    (∫ x in Ici 0, g x) = ∫ y in Ici 1, log y * g (unfolding y) := by
  rw [← unfolding_range, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici
    (fun x (hx : x ∈ Ici (1 : ℝ)) ↦
      (unfolding_deriv (zero_lt_one.trans_le hx)).hasDerivWithinAt) unfolding_strict.injOn]
  exact setIntegral_congr_fun measurableSet_Ici fun _ hx ↦ by
    rw [abs_of_nonneg (log_nonneg hx),smul_eq_mul]

theorem floor_sum (f : ℕ → ℝ) (hi : IntegrableOn (fun x : ℝ ↦ f ⌊x⌋₊) (Ici 0)) :
    HasSum f (∫ x in Ici (0 : ℝ), f ⌊x⌋₊) := by
  let s (n : ℕ) := Ico (n : ℝ) ((n : ℝ)+1)
  have he : (⋃ n, s n) = Ici 0 := by
    ext x
    rw [mem_iUnion, mem_Ici]
    exact ⟨fun ⟨n,h⟩ ↦ le_trans (Nat.cast_nonneg n) h.1,fun h ↦
      ⟨⌊x⌋₊,Nat.floor_le h,Nat.lt_floor_add_one x⟩⟩
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m n h
    exact disjoint_left.mpr fun x hx hx' ↦
      h ((Nat.floor_eq_on_Ico m x hx).symm.trans (Nat.floor_eq_on_Ico n x hx'))
  have ha (n : ℕ) : (∫ x in s n, f ⌊x⌋₊) = f n := by
    rw [setIntegral_congr_fun (g := fun _ ↦ f n) measurableSet_Ico
      (fun x hx ↦ congrArg f (Nat.floor_eq_on_Ico n x hx)), setIntegral_const,
      smul_eq_mul,Real.volume_real_Ico]
    simp
  rw [← he] at hi ⊢
  have hh := hasSum_integral_iUnion (s := s) (fun _ ↦ measurableSet_Ico) hd hi
  rwa [show (fun n ↦ ∫ x in s n, f ⌊x⌋₊) = f from funext ha] at hh

/-- All positive zeros with multiplicity are accounted for. Summability
is a conclusion, so the convention for divergent sums is irrelevant. -/
theorem rank_sum (f : ℕ → ℝ)
    (hi : IntegrableOn (fun y ↦ log y * f (rank y)) (Ici 1)) :
    HasSum f (∫ y in Ici 1, log y * f (rank y)) := by
  rw [show (∫ y in Ici 1, log y * f (rank y)) = ∫ x in Ici (0 : ℝ), f ⌊x⌋₊ from
    (unfolding_integral (fun x ↦ f ⌊x⌋₊)).symm]
  apply floor_sum
  rw [← unfolding_range, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
    (fun x (hx : x ∈ Ici (1 : ℝ)) ↦
      (unfolding_deriv (zero_lt_one.trans_le hx)).hasDerivWithinAt) unfolding_strict.injOn]
  refine hi.congr_fun ?_ measurableSet_Ici
  intro y hy
  dsimp only
  rw [abs_of_nonneg (log_nonneg hy), smul_eq_mul]
  rfl

end Prime

end MathPapers.OneSidedSmoothing
