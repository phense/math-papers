module

public import OneSidedSmoothing.CellSize

/-!
# Controlling real traces and the Fourier transforms of boundary terms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {p q : ℝ → ℝ} {F G : Spectrum} {m n x : ℝ}

theorem CellSize.mass_bound (hp : CellSize p m) : (∫ y, |p y|) ≤ m :=
  le_of_sq_le_sq ((hp.mass_of_support hp.off).trans hp.bound) hp.nn

theorem CellSize.anchor_bound (hp : CellSize p m) (hq : CellSize q n)
    (hx : x ∈ Icc (0:ℝ) 1) : |anchor p q x| ≤ m + 2*n := by
  have ha : |∫ y, p y| ≤ m := abs_integral_le_integral_abs.trans hp.mass_bound
  have hb : |primitive2 q 1| ≤ n := by
    rw [primitive2,← ramp_integral hq.l2 zero_le_one]
    refine abs_integral_le_integral_abs.trans ((integral_mono (ramp_product hq.l2 1).abs
      hq.l1.abs ?_).trans hq.mass_bound)
    intro y
    change |q y * ramp 1 y| ≤ |q y|
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    by_cases h : y ∈ Ioc (0:ℝ) 1
    · rw [ramp,indicator_of_mem h,abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact sub_le_self _ h.1.le
    simp [ramp,h]
  have hc : |∫ t in (0:ℝ)..x, q t| ≤ n := by
    rw [intervalIntegral.integral_of_le hx.1]
    exact abs_integral_le_integral_abs.trans
      ((setIntegral_le_integral hq.l1.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hq.mass_bound)
  rw [anchor]
  exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith))

structure JumpSize (F : Spectrum) (m : ℝ) : Prop where
  grid : Boundary F
  cap : ∀ t, ‖F t‖ ≤ m

theorem JumpSize.nn (hf : JumpSize F m) : 0 ≤ m := (norm_nonneg _).trans (hf.cap 0)

theorem JumpSize.mono (hf : JumpSize F m) (h : m ≤ n) : JumpSize F n :=
  ⟨hf.grid,fun t ↦ (hf.cap t).trans h⟩

theorem JumpSize.zero : JumpSize 0 0 := ⟨.zero,by simp⟩

theorem JumpSize.add (hf : JumpSize F m) (hg : JumpSize G n) : JumpSize (F+G) (m+n) :=
  ⟨hf.grid.add hg.grid,fun t ↦ (norm_add_le _ _).trans (add_le_add (hf.cap t) (hg.cap t))⟩

theorem JumpSize.sub (hf : JumpSize F m) (hg : JumpSize G n) : JumpSize (F-G) (m+n) :=
  ⟨hf.grid.sub hg.grid,fun t ↦ (norm_sub_le _ _).trans (add_le_add (hf.cap t) (hg.cap t))⟩

theorem JumpSize.mul (hf : JumpSize F m) (hg : JumpSize G n) : JumpSize (F*G) (m*n) :=
  ⟨hf.grid.mul hg.grid,fun t ↦ by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hf.cap _) (hg.cap _) (norm_nonneg _) hf.nn⟩

theorem JumpSize.sum {ι : Type*} {s : Finset ι} {f : ι → Spectrum} {r : ι → ℝ}
    (h : ∀ i ∈ s, JumpSize (f i) (r i)) : JumpSize (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))

theorem JumpSize.half (hf : JumpSize F m) :
    JumpSize ((fun _ ↦ ((1/2:ℝ):ℂ))*F) (m/2) := by
  refine ⟨(Boundary.const _).mul hf.grid,fun t ↦ ?_⟩
  rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hf.cap t]

theorem CellSize.edge_size (hp : CellSize p m) (hq : CellSize q n) :
    JumpSize (edge (anchor p q)) (2*m+4*n) := by
  refine ⟨boundary_edge _,fun t ↦ ?_⟩
  rw [edge]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hp.anchor_bound hq (left_mem_Icc.mpr zero_le_one),
    hp.anchor_bound hq (right_mem_Icc.mpr zero_le_one)]

end Entire

end MathPapers.OneSidedSmoothing
