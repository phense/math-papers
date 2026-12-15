module

public import OneSidedSmoothing.PhaseRecursion
public import OneSidedSmoothing.MajorSeries

/-!
# Controlling all the spatial profiles and all the jumps at once
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

open Layer

structure Control (u : Frames) (n : ℕ) (m : ℝ) : Prop where
  cell : CellSize (u n).cell m
  window : (input u n).Bounded (6*m)
  residue : (u n).residue.Bounded m

variable {p : ℝ → ℝ} {a m : ℝ} {u : Frames} {n : ℕ}

theorem Control.defect (h : Control u n m) : (defectLayer u n).Bounded (7*m) :=
  (h.residue.plus ((h.window.minus (h.window.flip n)).half)).mono (by linarith)

theorem Control.left (h : Control u n m) : (difference u n).Bounded (16*m) :=
  (h.defect.minus h.window).mono (by linarith only [h.cell.nn])

theorem Control.right (h : Control u n m) : (defectLayer u n).Bounded (16*m) :=
  h.defect.mono (by linarith only [h.cell.nn])

theorem Control.reflected (h : Control u n m) : (mirror (input u) n).Bounded (16*m) :=
  (h.window.flip n).mono (by linarith only [h.cell.nn])

theorem Orbit.control_zero (hu : Orbit p u) (hp : Best p) (ha : 24 ≤ a) :
    Control u 0 (major a 0) := by
  have hh : CellSize p 2 := ⟨⟨hp.1.toBoth,hp.1.off⟩,by norm_num,by norm_num; exact hp.norm_bound⟩
  have hi : Size (errorTerm p) (4*(3*2)) := by
    refine hh.transform.dominate (error_measurable hp.1) (by norm_num) fun t ↦ ?_
    have he : ‖errorTerm p t‖ ≤ 4*‖hat p t‖^2 := quadratic_error _
    exact he.trans (by nlinarith only [hp.1.hat_le t,norm_nonneg (hat p t)])
  rw [major]
  constructor
  · rw [hu.init]; exact hh.mono (by linarith)
  · unfold input
    rw [hu.init]
    exact ⟨hh.transform.mono (by linarith),JumpSize.zero.mono (by linarith)⟩
  · rw [hu.init]
    exact ⟨hi.mono (by linarith),JumpSize.zero.mono (by linarith)⟩

theorem Orbit.base_bound (hu : Orbit p u) (ha : 24 ≤ a)
    (hd : ∀ t, |t| * ‖hat p t‖ ≤ a) (t : ℝ) :
    ‖jet (mirror (defectLayer u) 0).part t‖ ≤ 3*a ∧
    ‖jet (mirror (input u) 0).part t‖ ≤ 3*a := by
  simp only [jet,mirror,Layer.flip,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,turn_norm,hu.value,input,hu.init,start]
  have hh := mul_le_mul_of_nonneg_left (phase_bound (hat p t)) (abs_nonneg t)
  exact ⟨by linarith only [hd t,ha,hh], by linarith only [hd t,ha]⟩

theorem Orbit.control (hu : Orbit p u) (hp : Best p) (ha : 24 ≤ a)
    (hd : ∀ t, |t| * ‖hat p t‖ ≤ a) (n : ℕ) : Control u n (major a n) := by
  have h₁ : 1 ≤ a := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hu.control_zero hp ha
    | succ k =>
      have hh (i : ℕ) (hi : i ≤ k) := ih i (Nat.lt_succ_of_le hi)
      have hl := cross_bound (X := difference u) (Y := mirror (defectLayer u))
        (m := fun i ↦ 16*major a i) (n := k) (fun i hi ↦ (hh i hi).left)
        (fun i hi ↦ (hh i hi).right.flip i) (fun t ↦ (hu.base_bound ha hd t).1)
      have hr := cross_bound (X := defectLayer u) (Y := mirror (input u))
        (m := fun i ↦ 16*major a i) (n := k) (fun i hi ↦ (hh i hi).right)
        (fun i hi ↦ (hh i hi).reflected) (fun t ↦ (hu.base_bound ha hd t).2)
      have he : (u (k+1)).residue.Bounded (major a (k+1)) := by
        rw [hu.layer]
        exact ((hl.plus hr).half).mono (by linarith only [major_cross h₁ k])
      have hq : CellSize (u (k+1)).cell (major a (k+1)) := by
        rw [hu.spatial]; exact he.1.raw_bound
      refine ⟨hq,⟨hq.transform.mono (by linarith only [hq.nn]),?_⟩,he⟩
      change JumpSize (u (k+1)).ends _
      rw [hu.edges]
      exact ((hh k le_rfl).cell.edge_size hq).mono (by linarith only [major_mono h₁ k])

end Entire

end MathPapers.OneSidedSmoothing
