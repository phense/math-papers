module

public import OneSidedSmoothing.JumpSize

/-!
# Two components for each order of the Fourier derivative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

/-- At order n we retain the ordinary derivative and the jumps from order n-1.
This indexing gives the same sign on both components under reflection. -/
structure Layer where
  part : Spectrum
  jump : Spectrum

namespace Layer

def plus (X Y : Layer) : Layer := ⟨X.part+Y.part,X.jump+Y.jump⟩
def minus (X Y : Layer) : Layer := ⟨X.part-Y.part,X.jump-Y.jump⟩
def half (X : Layer) : Layer :=
  ⟨(fun _ ↦ ((1/2:ℝ):ℂ))*X.part,(fun _ ↦ ((1/2:ℝ):ℂ))*X.jump⟩

def turn (k : ℕ) (F : Spectrum) : Spectrum := fun t ↦ Complex.ofReal ((-1:ℝ)^k)*conj (F t)
def flip (k : ℕ) (X : Layer) : Layer := ⟨turn k X.part,turn k X.jump⟩

def Step (X Y : Layer) := jet X.part = Y.part + Y.jump

def Bounded (X : Layer) (m : ℝ) : Prop := Size X.part m ∧ JumpSize X.jump m

variable {X X' Y Y' : Layer} {m n : ℝ}

theorem Step.plus (hx : Step X X') (hy : Step Y Y') :
    Step (X.plus Y) (X'.plus Y') := by
  funext t
  change _ * (X.part t + Y.part t) = _
  rw [mul_add]
  change jet X.part t + jet Y.part t = _
  rw [hx,hy]
  simp only [Layer.plus,Pi.add_apply]
  ring

theorem Step.minus (hx : Step X X') (hy : Step Y Y') :
    Step (X.minus Y) (X'.minus Y') := by
  funext t
  change _ * (X.part t - Y.part t) = _
  rw [mul_sub]
  change jet X.part t - jet Y.part t = _
  rw [hx,hy]
  simp only [Layer.minus,Pi.add_apply,Pi.sub_apply]
  ring

theorem Step.half (hx : Step X X') : Step X.half X'.half := by
  funext t
  simp only [Layer.half,jet,Pi.add_apply,Pi.mul_apply,mul_left_comm ((t:ℂ)*(-Complex.I))]
  have hh := congrFun hx t
  simp only [jet,Pi.add_apply] at hh
  rw [hh,mul_add]

theorem Step.flip (hx : Step X X') (k : ℕ) :
    Step (X.flip k) (X'.flip (k+1)) := by
  funext t
  have hh := congrArg (conj : ℂ → ℂ) (congrFun hx t)
  simp only [jet,Pi.add_apply,map_mul,map_add,Complex.conj_ofReal,map_neg,Complex.conj_I,
    neg_neg] at hh
  simp only [Layer.flip,turn,jet,Pi.add_apply,pow_succ,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_one]
  linear_combination -(Complex.ofReal ((-1:ℝ)^k)) * hh

theorem Bounded.mono (hx : Bounded X m) (h : m ≤ n) : Bounded X n :=
  ⟨hx.1.mono h,hx.2.mono h⟩

theorem Bounded.plus (hx : Bounded X m) (hy : Bounded Y n) :
    Bounded (X.plus Y) (m+n) := ⟨hx.1.add hy.1,hx.2.add hy.2⟩

theorem Bounded.minus (hx : Bounded X m) (hy : Bounded Y n) :
    Bounded (X.minus Y) (m+n) := ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

theorem Bounded.half (hx : Bounded X m) : Bounded X.half (m/2) :=
  ⟨hx.1.half,hx.2.half⟩

theorem turn_norm (k : ℕ) (F : Spectrum) (t : ℝ) : ‖turn k F t‖ = ‖F t‖ := by
  simp [turn]

theorem Bounded.flip (hx : Bounded X m) (k : ℕ) : Bounded (X.flip k) m := by
  have hm := hx.1.meas
  refine ⟨hx.1.minor (G := turn k X.part) (measurable_const.mul (Complex.continuous_conj.measurable.comp hm))
    (fun t ↦ (turn_norm k _ t).le),?_,?_⟩
  · exact (Boundary.const ((-1:ℝ)^k)).mul hx.2.grid.reflect
  · intro t
    rw [Layer.flip,turn_norm]
    exact hx.2.cap _

end Layer

end Entire

end MathPapers.OneSidedSmoothing
