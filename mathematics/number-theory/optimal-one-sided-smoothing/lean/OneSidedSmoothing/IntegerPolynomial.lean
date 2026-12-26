module

public import OneSidedSmoothing.Cost

/-!
# Operations on integer coefficient vectors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Trial

abbrev Vec := List ℤ

def plus : Vec → Vec → Vec
  | [], l => l
  | l, [] => l
  | a::l, b::k => (a+b)::plus l k

def times (u : ℤ) (l : Vec) : Vec := l.map (u * ·)

def product : Vec → Vec → Vec
  | [], _ => []
  | a::l,k => plus (times a k) (0::product l k)

def positive (l : Vec) : Bool := l.all (fun n ↦ 0 ≤ n)

def ceval : Vec → ℂ → ℂ
  | [],_ => 0
  | a::l,x => (a : ℂ) + x * ceval l x

end Trial

end MathPapers.OneSidedSmoothing
