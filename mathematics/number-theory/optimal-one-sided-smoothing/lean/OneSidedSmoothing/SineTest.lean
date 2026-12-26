module

public import OneSidedSmoothing.SeparatedTest

/-!
# A compactly supported direction whose sine transform has positive integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v : ℝ → ℝ} {a : ℝ}

theorem shift_moment (hv : Window v) (ho : ∀ x, x ∉ Ioo (0:ℝ) (1/4) → v x = 0)
    (ha : 0 < a) :
    Integrable (fun x ↦ slide a v x / x) ∧
    (∫ x, slide a v x / x) ∈ Icc ((a+1/4)⁻¹:ℝ) a⁻¹ := by
  have hi := (slide_both hv.toBoth a).l1
  have hm : (∫ x, slide a v x) = 1 := by
    unfold slide
    rw [integral_sub_right_eq_self,hv.mass]
  have hx (x : ℝ) : slide a v x * (a+1/4)⁻¹ ≤ slide a v x / x ∧
      slide a v x / x ≤ slide a v x * a⁻¹ := by
    unfold slide
    by_cases h : x-a ∈ Ioo (0:ℝ) (1/4)
    · rw [div_eq_mul_inv]
      have h₁ : a < x := by linarith [h.1]
      exact ⟨mul_le_mul_of_nonneg_left (inv_anti₀ (ha.trans h₁) (by linarith [h.2])) (hv.nn _),
        mul_le_mul_of_nonneg_left (inv_anti₀ ha h₁.le) (hv.nn _)⟩
    · simp [ho _ h]
  have hj : Integrable (fun x ↦ slide a v x/x) := by
    refine (hi.mul_const a⁻¹).mono' ((hi.aemeasurable.div aemeasurable_id).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg ((mul_nonneg (hv.nn _) (by positivity)).trans (hx x).1)]
    exact (hx x).2
  have hl := integral_mono (hi.mul_const _) hj (fun x ↦ (hx x).1)
  have hh := integral_mono hj (hi.mul_const _) (fun x ↦ (hx x).2)
  rw [integral_mul_const,hm,one_mul] at hl hh
  exact ⟨hj,hl,hh⟩

theorem positive_area : ∃ v, Direction v ∧ 2/3 ≤ sineArea v := by
  obtain ⟨v,w,hv,hw,ho,he⟩ := bump
  have hd := separated_direction hv hw ho he
  obtain ⟨hi,hl,_⟩ := shift_moment hv ho (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨hj,_,hh⟩ := shift_moment hv ho (by norm_num : (0:ℝ) < 3/4)
  have hk : Integrable (fun x ↦ separated v x / x) := by
    simp only [separated,Pi.sub_apply,sub_div]
    exact hi.sub hj
  refine ⟨_,hd,?_⟩
  rw [sine_area hd hk]
  simp only [separated,Pi.sub_apply,sub_div,integral_sub hi hj]
  norm_num at hl hh
  linarith only [hl,hh]

end Response

end MathPapers.OneSidedSmoothing
