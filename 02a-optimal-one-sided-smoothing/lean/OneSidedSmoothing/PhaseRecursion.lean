module

public import OneSidedSmoothing.LayerProduct
public import OneSidedSmoothing.QuadraticResidue
public import OneSidedSmoothing.TraceRegularity

/-!
# A closed recursion for the contact derivatives from the phase identity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

open Layer

structure Frame where
  cell : ℝ → ℝ
  ends : Spectrum
  residue : Layer

abbrev Frames := ℕ → Frame

def input (u : Frames) (n : ℕ) : Layer := ⟨hat (u n).cell,(u n).ends⟩

def defectLayer (u : Frames) (n : ℕ) : Layer :=
  (u n).residue.plus (((input u n).minus ((input u n).flip n)).half)

def difference (u : Frames) (n : ℕ) := (defectLayer u n).minus (input u n)
def mirror (X : Columns) (i : ℕ) := (X i).flip i

/-- Write d = 1 - D. The exact quadratic identity is
2W = (d - P) conj d + d conj P. -/
def nextLayer (u : Frames) (n : ℕ) : Layer :=
  ((cross (difference u) (mirror (defectLayer u)) n).plus
    (cross (defectLayer u) (mirror (input u)) n)).half

def start (p : ℝ → ℝ) : Frame := ⟨p,0,⟨errorTerm p,0⟩⟩

def advance (u : Frames) (n : ℕ) : Frame :=
  let Z := nextLayer u n
  let q := raw Z.part
  ⟨q,edge (anchor (u n).cell q),Z⟩

structure Orbit (p : ℝ → ℝ) (u : Frames) : Prop where
  init : u 0 = start p
  next : ∀ n, u (n+1) = advance u n

variable {p : ℝ → ℝ} {u v : Frames} {n : ℕ}

theorem advance_congr (he : ∀ i ≤ n, u i = v i) : advance u n = advance v n := by
  have ha (i : ℕ) (hi : i ≤ n) : input u i = input v i := by
    unfold input
    rw [he i hi]
  have hb (i : ℕ) (hi : i ≤ n) : defectLayer u i = defectLayer v i := by
    unfold defectLayer
    rw [ha i hi,he i hi]
  have hh : nextLayer u n = nextLayer v n := by
    unfold nextLayer
    rw [cross_congr (X := difference u) (X' := difference v)
      (Y' := mirror (defectLayer v)) (n := n) (fun i hi ↦ by
        unfold difference; rw [hb i hi,ha i hi]) (fun i hi ↦ by unfold mirror; rw [hb i hi]),
      cross_congr hb (Y' := mirror (input v)) (fun i hi ↦ by unfold mirror; rw [ha i hi])]
  unfold advance
  rw [hh,he _ le_rfl]

theorem history_recursion {E : Type*} (e : E) (f : (ℕ → E) → ℕ → E)
    (hf : ∀ {u v : ℕ → E} {n}, (∀ i ≤ n, u i = v i) → f u n = f v n) :
    ∃ u : ℕ → E, u 0 = e ∧ ∀ n, u (n+1) = f u n := by
  let h : ℕ → ℕ → E := Nat.rec (motive := fun _ ↦ ℕ → E) (fun _ ↦ e)
    (fun n g i ↦ if i = n+1 then f g n else g i)
  let u := fun n ↦ h n n
  have hh (n i : ℕ) (hi : i ≤ n) : h n i = u i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases he : i = n+1
      · rw [he]
      change (if i = n+1 then f (h n) n else h n i) = _
      rw [ite_eq_right he,ih (by omega)]
  refine ⟨u,rfl,fun n ↦ ?_⟩
  change (if n+1 = n+1 then f (h n) n else h n (n+1)) = _
  rw [ite_eq_left rfl,hf (hh n)]

theorem exists_orbit (p : ℝ → ℝ) : ∃ u, Orbit p u := by
  obtain ⟨u,h,g⟩ := history_recursion (start p) advance advance_congr
  exact ⟨u,h,g⟩

theorem Orbit.value (hu : Orbit p u) (t : ℝ) : (defectLayer u 0).part t = 1-phase (hat p t) := by
  simp only [defectLayer,input,hu.init,start,Layer.plus,Layer.minus,Layer.flip,turn,Layer.half,
    Pi.add_apply,Pi.mul_apply,Pi.sub_apply,pow_zero,Complex.ofReal_one,one_mul,
    errorTerm,Cubic.remainder,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem Orbit.layer (hu : Orbit p u) (n : ℕ) :
    (u (n+1)).residue = nextLayer u n := by rw [hu.next]; rfl

theorem Orbit.spatial (hu : Orbit p u) (n : ℕ) :
    (u (n+1)).cell = raw (u (n+1)).residue.part := by rw [hu.next]; rfl

theorem Orbit.edges (hu : Orbit p u) (n : ℕ) :
    (u (n+1)).ends = edge (anchor (u n).cell (u (n+1)).cell) := by rw [hu.next]; rfl

theorem Orbit.identity (hu : Orbit p u) :
    (u 0).residue.part =
    (fun _ ↦ ((1/2:ℝ):ℂ))*((difference u 0).part*(mirror (defectLayer u) 0).part+
      (defectLayer u 0).part*(mirror (input u) 0).part) := by
  funext t
  simp only [difference,Layer.minus,mirror,Layer.flip,turn,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,
    pow_zero,Complex.ofReal_one,one_mul,hu.value,input,hu.init,start,errorTerm,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination Causal.phase_identity (hat p t) / 2

end Entire

end MathPapers.OneSidedSmoothing
