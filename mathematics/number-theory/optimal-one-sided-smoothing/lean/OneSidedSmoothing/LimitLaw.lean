module

public import OneSidedSmoothing.Series

/-!
# Separation of laws by their tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p : ℝ → ℝ} {a : ℝ} {ν μ σ : Measure ℝ}

theorem tail_triangle {b c : ℝ} (hn : LawAt ν a) (hm : LawAt μ b) (hs : LawAt σ c) :
    tailDistance ν μ ≤ tailDistance σ ν + tailDistance σ μ := by
  unfold tailDistance
  have hu : Integrable (fun x ↦ |surv σ x - surv ν x|) :=
    (hs.surv_integrable.sub hn.surv_integrable).abs
  have hv : Integrable (fun x ↦ |surv σ x - surv μ x|) :=
    (hs.surv_integrable.sub hm.surv_integrable).abs
  rw [← integral_add hu hv]
  refine integral_mono (hn.surv_integrable.sub hm.surv_integrable).abs (hu.add hv)
    (fun x ↦ ?_)
  dsimp only [Pi.sub_apply,Pi.add_apply]
  rw [abs_sub_comm (surv σ x) (surv ν x)]
  exact abs_sub_le _ _ _

theorem tail_separates (hn : LawAt ν a) (hm : LawAt μ a) (he : tailDistance ν μ = 0) :
    ν = μ := by
  have := hn.1
  have := hm.1
  have hz : surv ν - surv μ =ᵐ[volume] 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (fun x ↦ abs_nonneg ((surv ν-surv μ) x))
      (hn.surv_integrable.sub hm.surv_integrable).abs).mp he
    exact hh.mono fun _ hx ↦ abs_eq_zero.mp hx
  apply Measure.ext_of_charFun
  funext t
  apply sub_eq_zero.mp
  rw [← char_sub hn hm, hat_congr hz]
  simp [hat]

end MathPapers.OneSidedSmoothing
