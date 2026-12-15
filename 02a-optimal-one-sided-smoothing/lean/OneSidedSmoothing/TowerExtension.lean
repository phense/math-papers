module

public import OneSidedSmoothing.TowerTaylor
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Continuation of the interior Taylor series to the whole complex plane
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {M D R : ℝ} {g : Profiles}

def term (g : Profiles) (n : ℕ) (z : ℂ) :=
  (g n 0 : ℂ) / (n.factorial:ℂ) * z^n

def extension (g : Profiles) (z : ℂ) := ∑' n, term g n z

theorem Tower.majorant (h : Tower g M D) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖term g n z‖ ≤ M*((D*R)^n/(n.factorial:ℝ)) := by
  have hc := h.growth n 0 ⟨le_rfl,zero_le_one⟩
  have hd := zero_le_one.trans h.base
  rw [term,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  calc
    _ ≤ M*D^n/(n.factorial:ℝ)*R^n := mul_le_mul
      (div_le_div_of_nonneg_right hc (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by have := h.nn; positivity)
    _ = _ := by rw [mul_pow]; ring

theorem Tower.differentiable (h : Tower g M D) : Differentiable ℂ (extension g) := by
  intro z
  let R := ‖z‖+1
  have hz : z ∈ Metric.ball (0:ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right]; unfold R; linarith
  have he := Complex.differentiableOn_tsum_of_summable_norm
    (F := term g) (U := Metric.ball (0:ℂ) R)
    ((Real.summable_pow_div_factorial (D*R)).mul_left M)
    (fun n ↦ by unfold term; fun_prop) Metric.isOpen_ball
    (fun n w hw ↦ h.majorant n w (by rw [Metric.mem_ball,dist_zero_right] at hw; exact hw.le))
  exact he.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem Tower.exp_bound (h : Tower g M D) (z : ℂ) :
    ‖extension g z‖ ≤ M * Real.exp (D*‖z‖) := by
  have hm := (Real.summable_pow_div_factorial (D*‖z‖)).mul_left M
  have hh (n : ℕ) := h.majorant n z le_rfl
  have hs := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (term g n z)) hh hm
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hh hm).trans_eq ?_)
  rw [tsum_mul_left,Real.exp_eq_exp_ℝ,(NormedSpace.expSeries_div_hasSum_exp (D*‖z‖)).tsum_eq]

theorem Tower.agrees (h : Tower g M D) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    extension g x = (g 0 x:ℂ) := by
  have hm := (Real.summable_pow_div_factorial (D*‖(x:ℂ)‖)).mul_left M
  have hs : Summable (fun n ↦ term g n x) :=
    Summable.of_norm_bounded hm (fun n ↦ h.majorant n x le_rfl)
  have he := (Complex.continuous_ofReal.tendsto _).comp (h.limit hx)
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  convert he using 1
  funext n
  simp [polynomial,term]

/-- The extension is required to match the real function only on the indicated
interval. In particular there is no assertion about an extension by zero. -/
def Continues (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (C D : ℝ), 0 ≤ C ∧ 0 < D ∧ Differentiable ℂ F ∧
    (∀ x ∈ Icc (0:ℝ) r, F x = (f x:ℂ)) ∧ ∀ z, ‖F z‖ ≤ C*Real.exp (D*‖z‖)

theorem profile_entire {p : ℝ → ℝ} (hp : Best p) : Continues (traceProfile p) 1 := by
  obtain ⟨g,M,D,h,he⟩ := profile_tower hp
  exact ⟨extension g,M,D,h.nn,zero_lt_one.trans_le h.base,h.differentiable,
    fun x hx ↦ (h.agrees hx).trans (congrArg Complex.ofReal (he hx)),h.exp_bound⟩

end Entire

end MathPapers.OneSidedSmoothing
