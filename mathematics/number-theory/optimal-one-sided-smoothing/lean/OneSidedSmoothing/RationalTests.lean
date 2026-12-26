module

public import OneSidedSmoothing.WeakTests
public import OneSidedSmoothing.SpectralTest

/-!
# Fourier tests on a fixed interval and convergence on a dense set
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

variable {v : ℝ → ℝ} {M : ℝ}

def crop (v : ℝ → ℝ) (x : ℝ) := flat x * v x

theorem crop_eq (v : ℝ → ℝ) : crop v = (Ioo (0:ℝ) 1).indicator v := by
  funext x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · simp [crop,flat,hx]
  · simp [crop,flat,hx]

theorem crop_off (v : ℝ → ℝ) (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : crop v x = 0 := by
  rw [crop_eq,indicator_of_notMem hx]

theorem crop_both (hv : MemLp v 2) : Both (crop v) :=
  ⟨flat_window.l2.integrable_mul hv, by rw [crop_eq];exact hv.indicator measurableSet_Ioo.nullMeasurableSet⟩

theorem crop_mass (hv : MemLp v 2) : squareMass (crop v) ≤ squareMass v := by
  refine integral_mono (crop_both hv).l2.integrable_sq hv.integrable_sq fun x ↦ ?_
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · simp [crop_eq,hx]
  · simpa only [crop_off _ _ hx,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (v x)

def test (q : ℚ × Bool) (x : ℝ) :=
  flat x * if q.2 then (wave q.1 x).re else (wave q.1 x).im

theorem test_mem (q : ℚ × Bool) : MemLp (test q) 2 := by
  refine flat_window.l2.of_le ?_ (ae_of_all _ fun x ↦ ?_)
  · unfold test
    apply flat_window.l1.aestronglyMeasurable.mul
    split <;> unfold wave <;> fun_prop
  · rw [test,norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    split
    · exact (Complex.abs_re_le_norm _).trans_eq (wave_norm _ _)
    · exact (Complex.abs_im_le_norm _).trans_eq (wave_norm _ _)

theorem test_pair (hv : MemLp v 2) (q : ℚ) :
    (∫ x, test (q,true) x * v x) = (hat (crop v) q).re ∧
    (∫ x, test (q,false) x * v x) = (hat (crop v) q).im := by
  have hi := integrable_wave_mul (crop_both hv).l1.ofReal q
  constructor
  · refine Eq.trans ?_ (integral_re hi)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change test _ x * v x = (wave q x * (crop v x:ℂ)).re
    simp [test,crop]
    ring
  · refine Eq.trans ?_ (integral_im hi)
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change test _ x * v x = (wave q x * (crop v x:ℂ)).im
    simp [test,crop]
    ring

theorem crop_subseq {u : ℕ → ℝ → ℝ} (hu : ∀ n, MemLp (u n) 2)
    (hM : ∀ n, squareMass (u n) ≤ M) :
    ∃ v : ℝ → ℝ, MemLp v 2 ∧ squareMass v ≤ M ∧ ∃ k : ℕ → ℕ,
      StrictMono k ∧ ∀ q : ℚ, Tendsto (fun n ↦ hat (crop (u (k n))) q) atTop
        (𝓝 (hat (crop v) q)) := by
  obtain ⟨v,hv,hm,k,hk,h⟩ := tests_subseq test test_mem hu hM
  refine ⟨v,hv,hm,k,hk,fun q ↦ ?_⟩
  have hr := h (q,true)
  have hi := h (q,false)
  simp only [(test_pair hv q).1,(test_pair (hu _) q).1] at hr
  simp only [(test_pair hv q).2,(test_pair (hu _) q).2] at hi
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  simpa only [Function.comp_apply,Complex.re_add_im] using hh

end Response

end MathPapers.OneSidedSmoothing
