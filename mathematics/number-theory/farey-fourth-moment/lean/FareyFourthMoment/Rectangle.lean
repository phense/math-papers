-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Heights
public import FareyFourthMoment.Rate
import Mathlib.Tactic

/-!
# Separating the denominator and coordinate cutoffs
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set MeasureTheory

def rectangles (n : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ i ∈ windowsAt Q, cellAt n (spanT Q) i

def outer (n : ℕ) (Q : ℝ) : Set ℝ := Icc 0 1 \ rectangles n Q

theorem measurable_rectangles (n : ℕ) (Q : ℝ) : MeasurableSet (rectangles n Q) :=
  (windowsAt Q).finite_toSet.measurableSet_biUnion (fun i _ ↦ measurable_cellAt n (spanT Q) i)

variable {n : ℕ} {Q L : ℝ}

theorem RangeBound.lift_index (w : RangeBound n Q L) {i : Index} (hi : i ∈ windowsAt Q) :
    i ∈ windowsAt (spanT Q) := w.frame.expand w.den w.qt hi

theorem RangeBound.disjoint (w : RangeBound n Q L) :
    (↑(windowsAt Q) : Set Index).PairwiseDisjoint (cellAt n (spanT Q)) := by
  refine w.frame.disjoint_upto w.den w.qt ?_
  unfold spanT
  linarith [w.lo, w.npos]

theorem RangeBound.rectangles_unit (w : RangeBound n Q L) :
    rectangles n Q ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  exact w.frame.cell_unit (w.lift_index hi) hx

theorem RangeBound.outer_side (w : RangeBound n Q L) {a q : ℕ} {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (ha : Nat.Coprime a q) (haq : a ≤ q)
    (hqs : (q : ℝ) ≤ 8*Q) (he : (q : ℝ)*x = a+y) (hy0 : 0 ≤ y)
    (hy : y ≤ 1/Q) (hs : y = 0 ∨ Q < q) : |U n x| ≤ 13*(L/Q) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := w.lpos
  have hQ := w.qpos
  have hc := w.center_height hq ha haq hqs
  have hxe : x = (a+y)/q := (eq_div_iff hp.ne').mpr (by rw [mul_comm,he])
  rcases hs with rfl | hs
  · rw [hxe,add_zero]
    linarith [show 0 ≤ L/Q by positivity]
  rcases hy0.eq_or_lt with h | h
  · rw [hxe,← h,add_zero]
    linarith [show 0 ≤ L/Q by positivity]
  have ha' : a < q := by
    have hu := mul_le_of_le_one_right hp.le hx.2
    exact_mod_cast (show (a : ℝ) < q by linarith)
  have hy' : y ∈ Icc (0 : ℝ) 1 :=
    ⟨hy0,hy.trans ((div_le_one hQ).mpr w.ge)⟩
  have h₁ := (U_increment w.order hq ha ha' hy').trans
    ((mul_le_mul_of_nonneg_left w.log hy0).trans
    ((mul_le_mul_of_nonneg_right hy hl.le).trans_eq (show 1/Q*L=L/Q by ring)))
  have h₂ : |U n y / q| ≤ 4*(L/Q) := by
    rw [abs_div,Nat.abs_cast,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (w.uniform hy') hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hs.le)
  rw [hxe,abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem RangeBound.outer_height (w : RangeBound n Q L) {x : ℝ} (hx : x ∈ outer n Q) :
    |U n x| ≤ 14*(L/Q) := by
  obtain ⟨a,q,hq,ha,hc,hs,he⟩ := dirichlet_window (w.ge.trans w.qt) w.frame.le hx.1
  let y := |(q : ℝ)*x-a|
  have ht : y = 0 ∨ Q < q := by
    rcases lt_or_ge Q (q : ℝ) with h | h
    · exact Or.inr h
    have h₀ := (w.frame.rest_upto w.den w.qt hx a q hq ha hc h).resolve_right (not_le.mpr he)
    exact Or.inl (by simp [y,h₀])
  have hy0 : 0 ≤ y := abs_nonneg _
  have hy : y ≤ 1/Q := he.le.trans w.width
  have hqs := hs.trans w.denom
  rcases le_total (a : ℝ) (q*x) with h | h
  · have hh : (q : ℝ)*x = a+y := by dsimp [y]; rw [abs_of_nonneg (by linarith)]; ring
    exact (w.outer_side hx.1 hq hc ha hqs hh hy0 hy ht).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg w.lpos.le w.qpos.le))
  · have hh : (q : ℝ)*(1-x) = ↑(q-a)+y := by
      dsimp [y]
      rw [Nat.cast_sub ha,abs_of_nonpos (by linarith)]
      ring
    have hm : 1-x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1.2,sub_le_self _ hx.1.1⟩
    have hu := w.outer_side hm hq ((Nat.coprime_self_sub_left ha).mpr hc)
      (Nat.sub_le _ _) hqs hh hy0 hy ht
    have hr := (reflect_U w.order hx.1).trans (w.tiny.trans w.dim)
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hr).1,(abs_le.mp hr).2]

end FareyFourthMoment
