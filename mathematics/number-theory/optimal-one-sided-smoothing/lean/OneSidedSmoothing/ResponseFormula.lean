module

public import OneSidedSmoothing.SineInversion

/-!
# Splitting the Green integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p f : ℝ → ℝ} {x : ℝ}

def greenIntegral (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y * green x y

theorem green_split (hx : x ∈ Ioc (0:ℝ) 1) (y : ℝ) :
    green x y = x * (Ioc (0:ℝ) 1).indicator (fun z ↦ 1-z) y -
      (Ioc (0:ℝ) x).indicator (fun z ↦ x-z) y := by
  by_cases h : y ∈ Ioc (0:ℝ) x
  · rw [green_left hx h,indicator_of_mem h,
      indicator_of_mem (show y ∈ Ioc (0:ℝ) 1 from ⟨h.1,h.2.trans hx.2⟩)]
    ring
  rw [indicator_of_notMem h,sub_zero]
  by_cases h' : y ∈ Ioc (0:ℝ) 1
  · rw [green_right hx.1 ⟨lt_of_not_ge (fun k ↦ h ⟨h'.1,k⟩),h'.2⟩,indicator_of_mem h']
  rw [indicator_of_notMem h',green_off hx y (fun k ↦ h' ⟨k.1,k.2.le⟩),mul_zero]

end Response

end MathPapers.OneSidedSmoothing
