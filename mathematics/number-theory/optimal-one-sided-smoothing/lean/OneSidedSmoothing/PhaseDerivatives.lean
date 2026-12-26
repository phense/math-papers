module

public import OneSidedSmoothing.PhaseControl

/-!
# Compatibility of the recursively computed layers with differentiation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

open Layer

variable {p : ℝ → ℝ} {a : ℝ} {u : Frames} {n : ℕ}

structure Follows (u : Frames) (n : ℕ) : Prop where
  input_step : (input u n).Step (input u (n+1))
  residue_step : (u n).residue.Step (u (n+1)).residue

theorem Follows.defect (h : Follows u n) : (defectLayer u n).Step (defectLayer u (n+1)) :=
  h.residue_step.plus ((h.input_step.minus (h.input_step.flip n)).half)

theorem Follows.diff (h : Follows u n) : (difference u n).Step (difference u (n+1)) :=
  h.defect.minus h.input_step

theorem Orbit.residue_step (hu : Orbit p u) (hh : ∀ i < n, Follows u i) :
    (u n).residue.Step (u (n+1)).residue := by
  rw [hu.layer]
  cases n with
  | zero =>
    let L : Layer := ⟨(difference u 0).part*(mirror (defectLayer u) 0).part,0⟩
    let R : Layer := ⟨(defectLayer u 0).part*(mirror (input u) 0).part,0⟩
    have hl := cross_start (difference u) (mirror (defectLayer u)) (Z := L) rfl
    have hr := cross_start (defectLayer u) (mirror (input u)) (Z := R) rfl
    unfold Step
    rw [hu.identity]
    exact (hl.plus hr).half
  | succ k =>
    rw [hu.layer]
    have h := hh k (Nat.lt_succ_self _)
    have hl := cross_step (X := difference u) (Y := mirror (defectLayer u)) (n := k)
      h.diff (fun i hi ↦ (hh i (Nat.lt_succ_of_le hi)).defect.flip i)
    have hr := cross_step (X := defectLayer u) (Y := mirror (input u)) (n := k)
      h.defect (fun i hi ↦ (hh i (Nat.lt_succ_of_le hi)).input_step.flip i)
    exact (hl.plus hr).half

structure Stable (u : Frames) : Prop where
  cells : ∀ n, Cell (u n).cell
  contact : ∀ n, Contact (u n).residue.part (u n).cell
  read : ∀ n, Readout (u (n+1)).residue.part (u (n+1)).cell
  two : ∀ n, MemLp (u n).residue.part 2
  grid : ∀ n, Boundary (u n).residue.jump

theorem Orbit.stable (hu : Orbit p u) (hp : Best p) : Stable u := by
  obtain ⟨C,hC,hd⟩ := fourier_decay hp
  have hc := hu.control hp (a := 24+C) (by linarith) (fun t ↦ by linarith [hd t])
  have hr (n : ℕ) : Readout (u (n+1)).residue.part (u (n+1)).cell := by
    rw [hu.spatial]
    exact (hc (n+1)).residue.1.read.2
  refine ⟨fun n ↦ (hc n).cell.toCell,?_,hr,fun n ↦ (hc n).residue.1.two,
    fun n ↦ (hc n).residue.2.grid⟩
  rintro (_|n)
  · rw [hu.init]; exact initial_contact hp
  · exact Readout.contact (hr n)

theorem Orbit.follows (hu : Orbit p u) (hp : Best p) (n : ℕ) : Follows u n := by
  have hs := hu.stable hp
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    have h := hu.residue_step ih
    refine ⟨?_,h⟩
    unfold Step input
    rw [hu.edges]
    exact anchor_jet (hs.cells k) (hs.cells (k+1)) (hs.contact k) (hs.read k)
      (hs.two _) (hs.grid _) h

def chart (u : Frames) (n : ℕ) := anchor (u n).cell (u (n+1)).cell

theorem Orbit.chart_ae (hu : Orbit p u) (hp : Best p) (n : ℕ) :
    ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → (u n).cell t = chart u n t := by
  have hs := hu.stable hp
  exact anchor_ae (hs.cells n) (hs.cells _) (hs.contact n) (hs.read n)
    (hs.two _) (hs.grid _) (hu.follows hp n).residue_step

theorem Orbit.bounds (hu : Orbit p u) (hp : Best p) (ha : 24 ≤ a)
    (hd : ∀ t, |t| * ‖hat p t‖ ≤ a) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |chart u n x| ≤ (3 * seed a) * rate a ^ n := by
  have hc := hu.control hp ha hd
  have hh : 1 ≤ a := by linarith
  exact ((hc n).cell.anchor_bound (hc (n+1)).cell hx).trans
    (by linarith only [major_mono hh n,major_exp hh n])

end Entire

end MathPapers.OneSidedSmoothing
