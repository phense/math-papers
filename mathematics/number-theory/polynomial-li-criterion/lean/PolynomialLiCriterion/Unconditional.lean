-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Criteria
public import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-!
# Specializations to the PaperLib RH axiom

Only the two declarations in this module use the registered RH pillar.
-/

public section
namespace PolynomialLi.Unconditional
open MathPapers.MertensFareyLi Polynomial

theorem polynomial_pos (P : ℤ[X]) (k : ℕ) (hk : 0 < P.eval (k : ℤ)) :
    0 < liCoeff (index P k) :=
  polynomial_pos_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero P k hk

theorem polynomial_test (P : ℤ[X]) (hd : 0 < P.natDegree)
    (hl : 0 < P.leadingCoeff) (h0 : P.eval 0 = 0) : Test liCoeff (index P) :=
  (sampling_criterion (sampling_polynomial hd hl h0)).mp
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end PolynomialLi.Unconditional
