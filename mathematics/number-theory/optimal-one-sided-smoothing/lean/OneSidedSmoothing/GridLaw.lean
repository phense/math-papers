module

public import OneSidedSmoothing.Barycentric

/-!
# Probability laws on a finite grid and their two moments
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Finset

def grid (N : ℕ) (c : ℕ → ℝ) : Measure ℝ :=
  ∑ j ∈ range (N+1), ENNReal.ofReal (c j) • Measure.dirac (j:ℝ)

def mean (N : ℕ) (c : ℕ → ℝ) : ℝ := ∑ j ∈ range (N+1), c j * j

def second (N : ℕ) (c : ℕ → ℝ) : ℝ := ∑ j ∈ range (N+1), c j * j^2

structure Weights (N : ℕ) (c : ℕ → ℝ) : Prop where
  nn : ∀ j, 0 ≤ c j
  mass : ∑ j ∈ range (N+1), c j = 1

variable {N : ℕ} {c : ℕ → ℝ}

theorem integrable_grid {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f (grid N c) := by
  rw [grid,integrable_finsetSum_measure]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem Weights.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Weights N c) (f : ℝ → E) :
    (∫ x, f x ∂grid N c) = ∑ j ∈ range (N+1), c j • f j := by
  have hi := integrable_grid (N := N) (c := c) f
  rw [grid] at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi)]
  apply sum_congr rfl
  intro j _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.nn j)]

theorem Weights.law (h : Weights N c) : LawAt (grid N c) (mean N c) := by
  refine ⟨⟨?_⟩,?_,integrable_grid _,h.integral _⟩
  · rw [grid,_root_.sum_apply]
    simp only [_root_.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem
      (Set.mem_univ _),mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ h.nn j),h.mass,ENNReal.ofReal_one]
  · rw [grid,ae_finsetSum_measure_iff]
    intro j _
    apply Measure.ae_smul_measure
    simp

theorem Weights.second (h : Weights N c) :
    (∫ x, x^2 ∂grid N c) = Histogram.second N c := h.integral (fun x ↦ x^2)

theorem Weights.char (h : Weights N c) (t : ℝ) :
    charFun (grid N c) t = ∑ j ∈ range (N+1), (c j:ℂ) * wave t j := by
  rw [charFun_apply_real,h.integral]
  simp only [wave,Complex.real_smul]

theorem Weights.periodic (h : Weights N c) (t : ℝ) (k : ℤ) :
    charFun (grid N c) (freq t k) = charFun (grid N c) t := by
  rw [h.char,h.char]
  apply sum_congr rfl
  intro j _
  simpa only [Int.cast_natCast] using congrArg (fun z : ℂ ↦ (c j:ℂ)*z)
    (freq_periodic t k j)

end Histogram

end MathPapers.OneSidedSmoothing
