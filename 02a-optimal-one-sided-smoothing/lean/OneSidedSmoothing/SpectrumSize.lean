module

public import OneSidedSmoothing.EdgeTransform
public import OneSidedSmoothing.ResponseConcentration
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Norm estimates for derivatives separated from their jumps
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

structure Size (F : Spectrum) (m : ℝ) : Prop where
  meas : Measurable F
  two : MemLp F 2
  cap : ‖two.toLp F‖ ≤ m

variable {F G : Spectrum} {m n : ℝ}

theorem Size.nn (hf : Size F m) : 0 ≤ m := (norm_nonneg _).trans hf.cap

theorem Size.mono (hf : Size F m) (h : m ≤ n) : Size F n :=
  ⟨hf.meas,hf.two,hf.cap.trans h⟩

theorem Size.square (hf : Size F m) : (∫ x, ‖F x‖^2) ≤ m^2 := by
  rw [← hf.two.norm_toLp_sq]
  gcongr
  exact hf.cap

theorem size_of_square (hm : Measurable F) (hi : MemLp F 2) (hn : 0 ≤ m)
    (h : (∫ x, ‖F x‖^2) ≤ m^2) : Size F m := by
  rw [← hi.norm_toLp_sq] at h
  exact ⟨hm,hi,le_of_sq_le_sq h hn⟩

theorem Size.zero : Size 0 0 := by
  refine size_of_square measurable_zero (MemLp.zero) le_rfl ?_
  simp

theorem Size.add (hf : Size F m) (hg : Size G n) : Size (F+G) (m+n) := by
  refine ⟨hf.meas.add hg.meas,hf.two.add hg.two,?_⟩
  rw [MemLp.toLp_add hf.two hg.two]
  exact (norm_add_le _ _).trans (add_le_add hf.cap hg.cap)

theorem Size.sub (hf : Size F m) (hg : Size G n) : Size (F-G) (m+n) := by
  refine ⟨hf.meas.sub hg.meas,hf.two.sub hg.two,?_⟩
  rw [MemLp.toLp_sub hf.two hg.two]
  exact (norm_sub_le _ _).trans (add_le_add hf.cap hg.cap)

theorem Size.sum {ι : Type*} {s : Finset ι} {f : ι → Spectrum} {r : ι → ℝ}
    (h : ∀ i ∈ s, Size (f i) (r i)) : Size (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))

theorem Size.dominate (hf : Size F m) (hg : Measurable G) (hn : 0 ≤ n)
    (he : ∀ t, ‖G t‖ ≤ n * ‖F t‖) : Size G (n*m) := by
  have hi : MemLp G 2 :=
    (hf.two.norm.const_mul n).of_le hg.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hn (norm_nonneg _))]
        exact he t)
  refine size_of_square hg hi (mul_nonneg hn hf.nn) ?_
  calc
    _ ≤ ∫ t, n^2*‖F t‖^2 := integral_mono hi.norm.integrable_sq
      (hf.two.norm.integrable_sq.const_mul _) fun t ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (he _) _
    _ ≤ _ := by
      rw [integral_const_mul,mul_pow]
      exact mul_le_mul_of_nonneg_left hf.square (sq_nonneg _)

theorem Size.minor (hf : Size F m) (hg : Measurable G)
    (he : ∀ t, ‖G t‖ ≤ ‖F t‖) : Size G m := by
  simpa only [one_mul] using hf.dominate hg zero_le_one (fun t ↦ by simpa using he t)

theorem Size.mul (hf : Size F m) (hg : Measurable G) (he : ∀ t, ‖G t‖ ≤ n) :
    Size (F*G) (m*n) := by
  rw [mul_comm m n]
  exact hf.dominate (hf.meas.mul hg) ((norm_nonneg _).trans (he 0)) fun t ↦ by
    rw [Pi.mul_apply,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

theorem Size.half (hf : Size F m) :
    Size ((fun _ ↦ ((1/2:ℝ):ℂ))*F) (m/2) := by
  have hm := hf.mul (G := fun _ ↦ ((1/2:ℝ):ℂ)) measurable_const
    (n := 1/2) (fun _ ↦ by norm_num)
  rw [mul_comm _ F,div_eq_mul_inv m]
  simpa only [one_div] using hm

end Entire

end MathPapers.OneSidedSmoothing
