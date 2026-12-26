module

public import OneSidedSmoothing.Tangent

/-!
# Subtraction in the space of variations
-/

@[expose] public section

open MeasureTheory

namespace MathPapers.OneSidedSmoothing

theorem Tangent.sub {q v : ℝ → ℝ} (hq : Tangent q) (hv : Tangent v) :
    Tangent (q-v) := by
  refine ⟨hq.toBoth.sub hv.toBoth,fun x hx ↦ ?_,?_⟩
  · rw [Pi.sub_apply,hq.off _ hx,hv.off _ hx,sub_zero]
  · rw [integral_sub' hq.l1 hv.l1,hq.zero,hv.zero,sub_zero]

end MathPapers.OneSidedSmoothing
