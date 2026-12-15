module

public import OneSidedSmoothing.FromPaper02

@[expose] public section

open MeasureTheory Filter Real Set Chebyshev
open scoped Topology

namespace MathPapers.OneSidedSmoothing
open MathPapers.OneSidedSmoothing.Prime

/-- The value, equality case, and sharp asymptotic cost on either side,
with their consequences for three prime counting functions. -/
theorem optimal_smoothing :
    J₀ = ((↑(Histogram.dyadic 0) + ∑' n, (Histogram.difference n:ℝ) : ℝ) : EReal) ∧
    Summable (fun n ↦ |(Histogram.difference n:ℝ)|) ∧
    (∀ n : ℕ, |(Histogram.dyadic n:ℝ) - seriesValue| ≤ (1/12)*(1/4:ℝ)^n) ∧
    (6123905/10000000 < seriesValue ∧ seriesValue < 6123935/10000000) ∧
    (∀ a : ℝ, 0 < a → ∃ (r : ℝ) (f : ℝ → ℝ), OptimalShape f r a ∧ Entire.Continues f r ∧
      let μ := law ((Ioo 0 r).indicator f)
      LawAt μ a ∧ FiniteCost μ ∧ J μ = seriesValue - log a ∧
      ∀ ν : Measure ℝ, LawAt ν a →
        minimum a ≤ extendedJ ν ∧ (extendedJ ν = minimum a ↔ ν = μ)) ∧
    0 < Response.coefficient ∧
    (∀ s : ℝ, Side s →
      Tendsto (fun u ↦ u*(primeInf s u-secondMain u)) atTop (𝓝 (-4*Response.coefficient))) ∧
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in atTop,
      log x * (2*π/√x * |psi x-x| - secondMain (log x)) ≤ -4*Response.coefficient+ε ∧
      log x * (2*π/√x * |theta x-x+√x| - secondMain (log x)) ≤ -4*Response.coefficient+ε ∧
      ∀ c : ℝ, |c| ≤ 2 →
        log x * (2*π/√x * |FromPaper02.count x c + √x| - secondMain (log x)) ≤
          -4*Response.coefficient+2*π*(25/4)+ε := by
  obtain ⟨he,hs,hr⟩ := Histogram.exact_rational_series
  exact ⟨he,hs,hr,Histogram.certified_interval,fun _ ha ↦ Entire.optimal_density ha,
    Response.coefficient_pos,fun _ hd ↦ FromPaper02.exact_second_cost hd,
    fun _ hε ↦ FromPaper02.exact_second_bounds hε⟩

end MathPapers.OneSidedSmoothing
