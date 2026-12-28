-- SPDX-License-Identifier: CC-BY-4.0
module

public import AbelNicolasErrors.Results
import PaperLib.NumberTheory.LSeries.RiemannHypothesis

/-! # Substitution of the registered PaperLib RH pillar -/

public theorem MathPapers.AbelNicolas.Canonical.results : MathPapers.AbelNicolas.Results :=
  MathPapers.AbelNicolas.results_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero
