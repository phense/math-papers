-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Terminal.TerminalRate

/-!
# Selection-independent reconstruction and bounds on the omitted tail

The tail below contains the raw terminal modulus. Below frequency one it
differs from the tail of the compensated integrand.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace MathPapers.FiniteBandFourierOptimization.Cutoff

open Plane

variable {a T : ℝ} {η : ℝ → Measure ℝ}

theorem family_exists (ha : 0 < a) : ∃ η : ℝ → Measure ℝ, ∀ t > 0, Solves (η t) a t := by
  choose η hη using fun t ↦ exists_solution ha t
  exact ⟨η,fun t _ ↦ hη t⟩

theorem selection_lipschitz (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    |‖charFun (η t) t‖-‖charFun (η u) u‖| ≤ a * |t-u| := by
  have hh := terminal_lipschitz.dist_le_mul _ (show a*t ∈ Ioi 0 from mul_pos ha ht)
    _ (show a*u ∈ Ioi 0 from mul_pos ha hu)
  rwa [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← mul_sub,abs_mul,abs_of_pos ha,
    (h t ht).terminal_scaled ha ht,(h u hu).terminal_scaled ha hu] at hh

theorem log_error (ht : 0 < T) :
    fullValue-(relativeValue T+log T) ≤ log (1+2*π/T) ∧ log (1+2*π/T) ≤ 2*π/T := by
  constructor
  · have hb := (relative_bounds ht).1
    rw [show 1+2*π/T = (T+2*π)/T by rw [add_div,div_self ht.ne'],
      log_div (by positivity) ht.ne']
    linarith only [hb]
  linarith only [log_le_sub_one_of_pos (show 0 < 1+2*π/T by positivity)]

theorem tail_bounds (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t) (ht : 0 < T) :
    let r := ‖charFun (η T) T‖
    let R := ∫ t in Ioi T, ‖charFun (η t) t‖/t
    0 ≤ r ∧ r < 1 ∧ r^2/2 ≤ -log (1-r)-r ∧ -log (1-r)-r ≤ R ∧
    R ≤ log (1+2*π/(a*T)) ∧ log (1+2*π/(a*T)) ≤ 2*π/(a*T) := by
  have hp := mul_pos ha ht
  obtain ⟨hl,hu⟩ := terminal_remainder hp
  rw [(terminal_tail hp).2] at hu
  dsimp only
  rw [← (h T ht).terminal_scaled ha ht,(selection_tail ha h ht).2]
  exact ⟨(terminal_range hp).1,terminal_lt_one hp,hl,hu,log_error hp⟩

/-- The diagonal integral is the actual extended-real infimum. -/
theorem reconstruct_minimum (ha : 0 < a) (h : ∀ t > 0, Solves (η t) a t) :
    IntegrableOn (fun t ↦ |kernel (η t) t|) (Ioi 0) ∧
    minimum a = ((∫ t in Ioi 0, kernel (η t) t : ℝ) : EReal) := by
  obtain ⟨hi,he⟩ := reconstruction ha h
  obtain ⟨p,hp⟩ := exists_best
  refine ⟨hi.abs,?_⟩
  rw [he,hp.minimum_eq ha,hp.value_eq]

/-- At mean one this combines absolute convergence, the value and the
uncompensated tail bound for every positive cutoff in one statement. -/
theorem terminal_reconstruction (h : ∀ t > 0, Solves (η t) 1 t) :
    IntegrableOn (fun t ↦ kernel (η t) t) (Ioi 0) ∧
    IntegrableOn (fun t ↦ |kernel (η t) t|) (Ioi 0) ∧
    J₀ = ((∫ t in Ioi 0, kernel (η t) t : ℝ) : EReal) ∧
    ∀ T > 0, IntegrableOn (fun t ↦ ‖charFun (η t) t‖/t) (Ioi T) ∧
      0 ≤ (∫ t in Ioi T, ‖charFun (η t) t‖/t) ∧
      (∫ t in Ioi T, ‖charFun (η t) t‖/t) ≤ 2*π/T := by
  obtain ⟨hi,he⟩ := reconstruct_minimum one_pos h
  refine ⟨(terminal_formula h).1,hi,he,?_⟩
  intro T ht
  obtain ⟨hj,hf⟩ := selection_tail one_pos h ht
  rw [one_mul] at hf
  rw [hf]
  exact ⟨hj,relative_error ht⟩

end MathPapers.FiniteBandFourierOptimization.Cutoff
