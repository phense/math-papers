module

public import OneSidedSmoothing.SpectrumSize

/-!
# Recovering one order of the spatial derivatives in square mean
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {p q : ℝ → ℝ} {F : Spectrum} {m n : ℝ}

structure CellSize (p : ℝ → ℝ) (m : ℝ) : Prop extends Cell p where
  nn : 0 ≤ m
  bound : squareMass p ≤ m^2

theorem CellSize.mono (hp : CellSize p m) (h : m ≤ n) : CellSize p n :=
  ⟨hp.toCell,hp.nn.trans h,hp.bound.trans (pow_le_pow_left₀ hp.nn h _)⟩

theorem CellSize.transform (hp : CellSize p m) : Size (hat p) (3*m) := by
  refine size_of_square (continuous_hat hp.l1).measurable hp.hat_two
    (mul_nonneg (by norm_num) hp.nn) ?_
  rw [hp.plancherel,mul_pow]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) hp.bound (squareMass_nonneg _) (sq_nonneg _)

theorem Size.exists_read (hf : Size F m) : ∃ q, Cell q ∧ Readout F q := by
  obtain ⟨r,hr,he⟩ := angular_pair hf.meas hf.two
  let q := (Ioo (0:ℝ) 1).indicator (amplify (-2) r)
  have hi : IntegrableOn (amplify (-2) r) (Ioo (0:ℝ) 1) :=
    ((interval_of_square hr 0 1).1.mono_set Ioo_subset_Ioc_self).const_mul (-2)
  have hq : Cell q :=
    ⟨⟨hi.integrable_indicator measurableSet_Ioo,(hr.const_mul (-2)).indicator measurableSet_Ioo.nullMeasurableSet⟩,
      fun _ h ↦ indicator_of_notMem h _⟩
  refine ⟨q,hq,?_⟩
  intro f h
  have hh (t : ℝ) : q t * f t = -2 * (r t*f t) := by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · rw [show q t = -2*r t from indicator_of_mem ht (amplify (-2) r),mul_assoc]
    simp [h.off _ ht]
  rw [he h.toBoth]
  simp_rw [hh]
  rw [integral_const_mul]
  ring

open scoped Classical in
def raw (F : Spectrum) : ℝ → ℝ :=
  if h : ∃ q, Cell q ∧ Readout F q then h.choose else 0

theorem Size.read (hf : Size F m) : Cell (raw F) ∧ Readout F (raw F) := by
  rw [raw,dite_eq_left hf.exists_read]
  exact hf.exists_read.choose_spec

theorem Size.spatial (hf : Size F m) (hq : Cell q) (he : Readout F q) : CellSize q m := by
  have hj : Integrable (fun t ↦ ‖F t‖ * ‖hat q t‖) :=
    hf.two.norm.integrable_mul hq.hat_two.norm
  have hh : π * squareMass q ≤ ∫ t, ‖F t‖ * ‖hat q t‖ := by
    have hu : Integrable (fun t ↦ (F t * conj (hat q t)).re) :=
      (hf.two.integrable_mul hq.hat_two.star).re
    have hk : (∫ t, -(F t * conj (hat q t)).re) ≤ ∫ t, ‖F t‖ * ‖hat q t‖ :=
      integral_mono hu.neg hj fun t ↦ by
        change -(F t * conj (hat q t)).re ≤ _
        apply (neg_le_abs _).trans
        simpa [norm_mul] using Complex.abs_re_le_norm (F t * conj (hat q t))
    rw [integral_neg,he hq,neg_mul,neg_neg] at hk
    simpa only [squareMass,sq] using hk
  have hs := square_cauchy hf.two.norm hq.hat_two.norm
  change (∫ t, ‖F t‖ * ‖hat q t‖)^2 ≤ (∫ t, ‖F t‖^2) * (∫ t, ‖hat q t‖^2) at hs
  rw [hq.plancherel] at hs
  refine ⟨hq,hf.nn,?_⟩
  rcases (squareMass_nonneg q).eq_or_lt with hz|hz
  · rw [← hz]; exact sq_nonneg _
  have hp := Real.pi_pos
  have hk := (pow_le_pow_left₀ (mul_nonneg hp.le hz.le) hh 2).trans
    (hs.trans (mul_le_mul_of_nonneg_right hf.square (mul_nonneg (by positivity) hz.le)))
  change (π*squareMass q)^2 ≤ m^2*(2*π*squareMass q) at hk
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π*squareMass q)
  nlinarith only [hk,mul_nonneg (show 0 ≤ π^2-2*π by nlinarith [Real.pi_gt_three])
    (sq_nonneg (squareMass q))]

theorem Size.raw_bound (hf : Size F m) : CellSize (raw F) m :=
  hf.spatial hf.read.1 hf.read.2

end Entire

end MathPapers.OneSidedSmoothing
