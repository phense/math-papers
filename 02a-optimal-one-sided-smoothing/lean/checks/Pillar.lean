import OneSidedSmoothing.Core
import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Dependency comparison with the registered PaperLib pillar

This comparison is isolated from the default build and from FromPaper02.lean.
The pinned PaperLib snapshot registers an external megatheorem. Its
name is an extra axiom in this check. Use Paper02.lean for a proof with
only standard axioms.
-/

set_option warningAsError true
set_option autoImplicit false

open Filter Real
open scoped Topology
open MathPapers.OneSidedSmoothing MathPapers.OneSidedSmoothing.Prime
open PaperLib.RiemannZeta (re_eq_half_of_eq_zero)

namespace MathPapers.OneSidedSmoothing.PillarComparison

theorem sharp {s : ℝ} (hs : Side s) :
    Tendsto (fun u ↦ u*(primeInf s u-secondMain u)) atTop (𝓝 (-4*Response.coefficient)) :=
  Response.prime_correction re_eq_half_of_eq_zero hs

set_option pp.privateNames true

#check sharp
#print axioms sharp
#check re_eq_half_of_eq_zero
#print axioms re_eq_half_of_eq_zero

end MathPapers.OneSidedSmoothing.PillarComparison
