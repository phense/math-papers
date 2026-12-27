-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.Interlacing. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.TailCutoff
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A real Rolle argument counting zeros from one endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {f g : ℝ → ℝ} {S : Finset ℝ} {A X r : ℝ}

/-- Select a derivative zero strictly between each root and the next one. -/
theorem interlacing (hd : ∀ x, HasDerivAt f (g x) x)
    (hs : S.Nonempty) (hz : ∀ x ∈ S, f x = 0) :
    ∃ R : Finset ℝ, R.card = S.card - 1 ∧ Disjoint R S ∧ ∀ y ∈ R,
      g y = 0 ∧ ∃ x ∈ S, x < y ∧ y < S.max' hs := by
  let m := S.max' hs
  let D := S.erase m
  have hm : m ∈ S := S.max'_mem hs
  have step (x : ℝ) (hx : x ∈ D) :
      ∃ y : ℝ, g y = 0 ∧ x < y ∧ ∀ z ∈ S, x < z → y < z := by
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    have hl := (S.le_max' x hx').lt_of_ne hne
    let V := S.filter (x < ·)
    have hv : V.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,hl⟩⟩
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp (V.min'_mem hv)
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_zero hb hc.continuousOn
      ((hz x hx').trans (hz _ ha).symm) (fun u _ ↦ hd u)
    exact ⟨y,hy',hy.1,fun z hZ hxz ↦
      hy.2.trans_le (V.min'_le z (Finset.mem_filter.mpr ⟨hZ,hxz⟩))⟩
  choose! u hu using step
  have hlt : StrictMonoOn u (D : Set ℝ) := by
    intro x hx y hy hxy
    exact ((hu x hx).2.2 y (Finset.mem_erase.mp hy).2 hxy).trans (hu y hy).2.1
  refine ⟨D.image u,(Finset.card_image_iff.mpr hlt.injOn).trans
    (Finset.card_erase_of_mem hm),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro y hy hS
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (lt_irrefl _) ((hu x hx).2.2 _ hS (hu x hx).2.1)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
  exact ⟨(hu x hx).1,x,hx',(hu x hx).2.1,
    (hu x hx).2.2 m hm ((S.le_max' x hx').lt_of_ne hne)⟩

theorem primitive_majorized (hd : ∀ x, HasDerivAt f (g x) x)
    (hr : 0 ≤ r) (hx : r ≤ X) (hz : f r = 0) (ha : 0 ≤ A) {n : ℕ}
    (hu : ∀ x ∈ Icc r X, g x ≤ A*x^n/n.factorial) :
    f X ≤ A*X^(n+1)/(n+1).factorial := by
  let F (x : ℝ) := f x-A*x^(n+1)/(n+1).factorial
  have he (x : ℝ) : HasDerivAt F (g x-A*x^n/n.factorial) x := by
    have hl := (hd x).sub ((((hasDerivAt_id' x).pow (n+1)).const_mul A).div_const
      ((n+1).factorial : ℝ))
    convert hl using 1
    rw [Nat.factorial_succ]
    push_cast
    simp only [mul_one]
    field_simp
  have hl : AntitoneOn F (Icc r X) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ ↦ (he x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (he x).hasDerivWithinAt) ?_
    exact fun x h ↦ sub_nonpos.mpr (hu x (interior_subset h))
  have hh := hl (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  unfold F at hh
  linarith only [hh,hz,show 0 ≤ A*r^(n+1)/(n+1).factorial by positivity]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
