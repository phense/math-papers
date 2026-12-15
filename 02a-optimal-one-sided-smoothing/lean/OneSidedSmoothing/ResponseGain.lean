module

public import OneSidedSmoothing.ResponseUpper
public import OneSidedSmoothing.ResponseLower
public import OneSidedSmoothing.Auxiliary
public import OneSidedSmoothing.SecondPsi

/-!
# The exact coefficient for optimal shape changes
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime Chebyshev

variable {p q v : ℝ → ℝ} {a b s : ℝ}

def values (p : ℝ → ℝ) : Set ℝ :=
  {b | ∃ v, Direction v ∧ Q p v + ell p v = b}

def gain (p : ℝ → ℝ) := -sInf (values p)

theorem direction_zero : Direction 0 := by
  refine ⟨⟨⟨integrable_zero _ _ _, MemLp.zero⟩,fun _ _ ↦ rfl,by simp⟩,?_⟩
  unfold jetWeight
  simp [hat]

theorem zero_value (p : ℝ → ℝ) : (0:ℝ) ∈ values p := by
  refine ⟨0,direction_zero,?_⟩
  simp [Q,ell,form,forcing,transverse,linearTerm,hat]

theorem cost_floor (hp : Best p) : -logSlack p ∈ lowerBounds (values p) := by
  rintro _ ⟨v,hv,rfl⟩
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact hc'.not_ge (comparison_order (shape_lower_bound hp) (shape_upper_of_form hp hv hc))

theorem gain_le_cost (hp : Best p) (hv : Direction v) : -gain p ≤ Q p v + ell p v := by
  rw [gain,neg_neg]
  exact csInf_le ⟨_,cost_floor hp⟩ ⟨v,hv,rfl⟩

theorem shape_limit (hp : Best p) : ShapeLimit p (gain p) := by
  intro ε he
  refine ⟨shape_lower_of_form hp fun _ hv ↦ (sub_lt_self _ he).trans_le (gain_le_cost hp hv),?_⟩
  have hh : sInf (values p) < -gain p+ε := by
    rw [gain, neg_neg]
    exact lt_add_of_pos_right _ he
  obtain ⟨_,⟨v,hv,rfl⟩,hb⟩ := exists_lt_of_csInf_lt (show (values p).Nonempty from
    ⟨_,zero_value p⟩) hh
  exact shape_upper_of_form hp hv hb

theorem gain_eq (hp : Best p) (hq : Best q) : gain p = gain q := by
  have h := tendsto_nhds_unique ((shape_limit hp).model hp) ((shape_limit hq).model hq)
  linarith only [h]

def coefficient : ℝ := gain (Classical.choose exists_best)

theorem coefficient_eq (hp : Best p) : coefficient = gain p :=
  gain_eq (Classical.choose_spec exists_best) hp

theorem exact_gain (hp : Best p) : ShapeLimit p coefficient := by
  rw [coefficient_eq hp]
  exact shape_limit hp

theorem model_correction :
    Tendsto (fun u ↦ u*(modelInf u-secondMain u)) atTop (𝓝 (-4*coefficient)) := by
  obtain ⟨p,hp⟩ := exists_best
  exact (exact_gain hp).model hp

theorem prime_correction (rh : RiemannHypothesis) (hs : Side s) :
    Tendsto (fun u ↦ u*(primeInf s u-secondMain u)) atTop (𝓝 (-4*coefficient)) := by
  obtain ⟨p,hp⟩ := exists_best
  exact (exact_gain hp).prime hp rh hs

theorem psi_correction (rh : RiemannHypothesis) (he : 0 < a) :
    ∀ᶠ x in atTop, log x * ((2*π/√x) * |psi x - x| - secondMain (log x)) ≤ -4*coefficient+a := by
  obtain ⟨p,hp⟩ := exists_best
  exact (exact_gain hp).psi_bound hp rh he

end Response

end MathPapers.OneSidedSmoothing
