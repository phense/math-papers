-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Relative
public import FareyFourthMoment.Wide
import Mathlib.Tactic

/-!
# The fourth-power profile before collapsing the cells to atoms

The density is expressed relative to N dx. The integral is a product of
two truncations. Both discard only nonnegative terms.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

def spreadTerm (N : ℕ) (S : ℝ) (i : Index) : ℝ → ℝ :=
  (cellAt N S i).indicator (fun x ↦ (F (coord N i x) / i.1)^4)

def spread (N : ℕ) (S : ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ windowsAt S, spreadTerm N S i x

def spreadMass (N : ℕ) (S : ℝ) := (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, spread N S x

variable {N : ℕ} {S x : ℝ} {i : Index}

theorem spreadTerm_integrable (N : ℕ) (S : ℝ) (i : Index) :
    IntegrableOn (spreadTerm N S i) (Icc 0 1) := by
  have hc : Continuous (coord N i) := by
    unfold coord
    by_cases h : i.2.2 = true <;> simp [h] <;> fun_prop
  have hi := (((continuous_F.comp hc).div_const (i.1 : ℝ)).pow 4).continuousOn
    (s := Icc (0 : ℝ) 1)
  exact hi.integrableOn_Icc.indicator (measurable_cellAt N S i)

theorem spread_integrable (N : ℕ) (S : ℝ) : IntegrableOn (spread N S) (Icc 0 1) :=
  integrable_finsetSum _ fun i _ ↦ spreadTerm_integrable N S i

theorem Wide.spread_cell (w : Wide N S) (hi : i ∈ windowsAt S) (hx : x ∈ cellAt N S i) :
    spread N S x = (F (coord N i x) / i.1)^4 := by
  rw [spread, Finset.sum_eq_single_of_mem i hi, spreadTerm, indicator_of_mem hx]
  intro j hj hne
  exact indicator_of_notMem
    (Set.disjoint_left.mp (w.frame.cells_disjoint w.gap hi hj hne.symm) hx) _

theorem spread_off (hx : x ∉ arcsAt N S) : spread N S x = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact indicator_of_notMem (fun he ↦ hx (mem_iUnion₂.mpr ⟨j,hj,he⟩)) _

theorem Frame.spread_term (w : Frame N S) (hi : i ∈ windowsAt S) :
    (N : ℝ) * (∫ x in Icc (0 : ℝ) 1, spreadTerm N S i x) =
      (∫ t in (0 : ℝ)..S, F t ^ 4) * (1/(i.1 : ℝ)^5) := by
  rw [spreadTerm, setIntegral_indicator (measurable_cellAt _ _ _),
    inter_eq_right.mpr (w.cell_unit hi), w.integral_cell hi]
  simp only [w.coord_point hi,div_pow,intervalIntegral.integral_div]
  ring

theorem Frame.spread_mass (w : Frame N S) :
    spreadMass N S = 2 * (∫ t in (0 : ℝ)..S, F t ^ 4) *
      ∑ q ∈ Finset.Icc 1 ⌊S⌋₊, weight q := by
  unfold spreadMass spread
  rw [integral_finsetSum _ (fun i _ ↦ spreadTerm_integrable N S i),
    Finset.mul_sum]
  have he := family_weight (Finset.Icc 1 ⌊S⌋₊)
  change selectedWeight (windowsAt S) = _ at he
  rw [mul_comm (2:ℝ), mul_assoc, ← he, selectedWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hi ↦ w.spread_term hi

theorem Frame.spread_deficit (w : Frame N S)
    (hi : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ))) :
    2 * (∫ t in Ioi S, F t ^ 4) ≤ C₄ - spreadMass N S := by
  let A := ∑' q, weight q
  have ha : 1 ≤ A := by
    have hh := weight_summable.sum_le_tsum ({1} : Finset ℕ) (fun q _ ↦ weight_nonneg q)
    simpa [A,weight] using hh
  have hu : (∑ q ∈ Finset.Icc 1 ⌊S⌋₊, weight q) ≤ A :=
    weight_summable.sum_le_tsum _ (fun q _ ↦ weight_nonneg q)
  have he : (∫ t in (0 : ℝ)..S, F t ^ 4) + (∫ t in Ioi S, F t ^ 4) = I :=
    intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi w.hp.le))
  have hs : 0 ≤ ∫ t in (0 : ℝ)..S, F t ^ 4 := by
    rw [intervalIntegral.integral_of_le w.hp.le]
    exact integral_nonneg fun _ ↦ fourth_nonneg _
  have ht : 0 ≤ ∫ t in Ioi S, F t ^ 4 := integral_nonneg fun _ ↦ fourth_nonneg _
  rw [w.spread_mass,total_eq,← he]
  change _ ≤ 2 * _ * A - _
  linarith only [mul_le_mul_of_nonneg_left hu hs,le_mul_of_one_le_right ht ha]

theorem Frame.spread_le (w : Frame N S)
    (hi : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ))) : spreadMass N S ≤ C₄ :=
  sub_nonneg.mp ((mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ fourth_nonneg _)).trans
    (w.spread_deficit hi))

end FareyFourthMoment
