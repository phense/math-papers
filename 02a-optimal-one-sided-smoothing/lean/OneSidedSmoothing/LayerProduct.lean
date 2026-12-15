module

public import OneSidedSmoothing.FourierLayer

/-!
# A product rule with no binomial coefficients for piecewise derivatives
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

open Layer

abbrev Columns := ℕ → Layer

/-- Higher derivatives of a product of transforms. The first term assigns one
derivative to the second factor. Each boundary term transfers all remaining
derivatives to that factor. -/
def cross (X Y : Columns) (n : ℕ) : Layer :=
  ⟨(X n).part * jet (Y 0).part +
    ∑ j ∈ Finset.range n, (X (j+1)).jump * (Y (n-j)).part,
   ∑ j ∈ Finset.range n, (X (j+1)).jump * (Y (n-j)).jump⟩

variable {X Y X' Y' : Columns} {n : ℕ}

theorem cross_congr (hx : ∀ i ≤ n, X i = X' i) (hy : ∀ i ≤ n, Y i = Y' i) :
    cross X Y n = cross X' Y' n := by
  have he (f : Layer → Spectrum) :
      (∑ j ∈ Finset.range n, (X (j+1)).jump * f (Y (n-j))) =
        ∑ j ∈ Finset.range n, (X' (j+1)).jump * f (Y' (n-j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hx _ (Finset.mem_range.mp hj),hy _ (Nat.sub_le n j)]
  unfold cross
  rw [hx n le_rfl,hy 0 (Nat.zero_le _),he Layer.part,he Layer.jump]

theorem cross_start (X Y : Columns) {Z : Layer} (h : Z.part = (X 0).part * (Y 0).part) :
    Z.Step (cross X Y 0) := by
  funext t
  simp [jet,h,cross]
  ring

theorem cross_step (hx : (X n).Step (X (n+1)))
    (hy : ∀ i ≤ n, (Y i).Step (Y (i+1))) :
    (cross X Y n).Step (cross X Y (n+1)) := by
  have he : jet (∑ j ∈ Finset.range n, (X (j+1)).jump * (Y (n-j)).part) =
      (∑ j ∈ Finset.range n, (X (j+1)).jump * (Y (n+1-j)).part)+
       ∑ j ∈ Finset.range n, (X (j+1)).jump * (Y (n+1-j)).jump := by
    rw [← Finset.sum_add_distrib]
    funext t
    rw [jet,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h := Finset.mem_range.mp hj
    have hu := congrFun (hy (n-j) (Nat.sub_le _ _)) t
    rw [show n-j+1 = n+1-j by omega] at hu
    simp only [Pi.mul_apply,Pi.add_apply,jet] at *
    linear_combination (X (j+1)).jump t * hu
  have hs (F G : Spectrum) : jet (F + G) = jet F + jet G := by
    funext t
    simp only [jet,Pi.add_apply,mul_add]
  have hm (F G : Spectrum) : jet (F*G) = jet F * G := by
    funext t
    simp only [jet,Pi.mul_apply,mul_assoc]
  have h₀ : jet (Y 0).part = (Y 1).part + (Y 1).jump := hy 0 (Nat.zero_le _)
  have h₁ : jet (X n).part = (X (n+1)).part+(X (n+1)).jump := hx
  unfold Step
  simp only [cross]
  rw [hs,hm,he,Finset.sum_range_succ,Finset.sum_range_succ,
    show n+1-n = 1 by omega,h₀,h₁]
  ring

def costOfCross (m : ℕ → ℝ) (L : ℝ) (n : ℕ) :=
  m n * L + ∑ j ∈ Finset.range n, m (j+1) * m (n-j)

theorem cross_bound {m : ℕ → ℝ} {L : ℝ}
    (hx : ∀ i ≤ n, (X i).Bounded (m i)) (hy : ∀ i ≤ n, (Y i).Bounded (m i))
    (hL : ∀ t, ‖jet (Y 0).part t‖ ≤ L) :
    (cross X Y n).Bounded (costOfCross m L n) := by
  have hu := hx n le_rfl
  have hh : Measurable (jet (Y 0).part) := by
    refine Measurable.mul ?_ (hy 0 (Nat.zero_le _)).1.meas
    fun_prop
  constructor
  · refine (hu.1.mul hh hL).add
      (Size.sum (r := fun j ↦ m (j+1)*m (n-j)) fun j hj ↦ ?_)
    have ha := (hx (j+1) (Finset.mem_range.mp hj)).2
    have hb := (hy (n-j) (Nat.sub_le _ _)).1
    rw [mul_comm,mul_comm (m (j+1))]
    exact hb.mul ha.grid.continuous.measurable ha.cap
  · refine (JumpSize.sum (s := Finset.range n) (r := fun j ↦ m (j+1)*m (n-j))
      (f := fun j ↦ (X (j+1)).jump * (Y (n-j)).jump) fun j hj ↦ ?_).mono ?_
    · exact (hx (j+1) (Finset.mem_range.mp hj)).2.mul (hy (n-j) (Nat.sub_le _ _)).2
    exact le_add_of_nonneg_left (mul_nonneg hu.1.nn ((norm_nonneg _).trans (hL 0)))

end Entire

end MathPapers.OneSidedSmoothing
