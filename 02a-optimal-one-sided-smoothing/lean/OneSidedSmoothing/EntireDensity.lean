module

public import OneSidedSmoothing.TowerExtension

/-!
# Entire continuation of the unique optimal density from its support
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {p : ℝ → ℝ} {a r : ℝ}

theorem shape_entire (hp : Best p) (hr : 0 < r) : Continues (shape p r) r := by
  obtain ⟨g,M,D,h,he⟩ := profile_tower hp
  let S := extension (integrated g)
  let c : ℂ := ↑(r⁻¹ / first p)
  let b := r⁻¹
  have hb : 0 < b := inv_pos.mpr hr
  have hD := zero_lt_one.trans_le h.base
  have hm := h.nn
  refine ⟨fun z ↦ c * (S 1-S (b*z)), ‖c‖*(‖S 1‖+M),D*b,
    by positivity,by positivity,?_,?_,?_⟩
  · have hs : Differentiable ℂ S := h.integrate.differentiable
    fun_prop
  · intro x hx
    have hy : b*x ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hb.le hx.1,(inv_mul_le_iff₀ hr).mpr (by simpa using hx.2)⟩
    have hs (y : ℝ) (hy' : y ∈ Icc (0:ℝ) 1) :
        S y = ((∫ t in (0:ℝ)..y, traceProfile p t : ℝ):ℂ) := by
      refine (h.integrate.agrees hy').trans (congrArg Complex.ofReal ?_)
      refine intervalIntegral.integral_congr fun t ht ↦ he ?_
      rw [uIcc_of_le hy'.1] at ht
      exact ⟨ht.1,ht.2.trans hy'.2⟩
    have h₁ := hs 1 ⟨zero_le_one,le_rfl⟩
    rw [Complex.ofReal_one] at h₁
    have hh := hp.1.profile_continuous
    have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh.intervalIntegrable 0 (b*x)) (hh.intervalIntegrable (b*x) 1)
    change c * (S 1-S ((b:ℂ)*x)) = (shape p r x : ℂ)
    rw [← Complex.ofReal_mul,hs _ hy,h₁,← hj,← Complex.ofReal_sub,add_sub_cancel_left]
    change c * _ = ((r⁻¹ * ((∫ t in b*x..1, traceProfile p t) / first p):ℝ):ℂ)
    unfold c
    rw [← Complex.ofReal_mul]
    congr 1
    ring
  · intro z
    have hh : ‖S ((b:ℂ)*z)‖ ≤ M*Real.exp (D*b*‖z‖) := by
      simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le,mul_assoc]
        using h.integrate.exp_bound ((b:ℂ)*z)
    have he' : ‖S 1‖ ≤ ‖S 1‖*Real.exp (D*b*‖z‖) :=
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
    rw [norm_mul,mul_assoc ‖c‖,add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add he' hh)) (norm_nonneg _)

/-- The density agrees, up to both one-sided traces, with an entire function of
exponential type. Every competitor is a Borel probability law of the given mean. -/
theorem optimal_density (ha : 0 < a) :
    ∃ (r : ℝ) (f : ℝ → ℝ), OptimalShape f r a ∧ Continues f r ∧
      let μ := law ((Ioo 0 r).indicator f)
      LawAt μ a ∧ FiniteCost μ ∧ J μ = seriesValue - log a ∧
      ∀ ν : Measure ℝ, LawAt ν a →
        minimum a ≤ extendedJ ν ∧ (extendedJ ν = minimum a ↔ ν = μ) := by
  obtain ⟨p,hp⟩ := exists_best
  have hr := div_pos ha hp.1.smooth_window.first_pos
  refine ⟨_,_,hp.optimal_shape ha,shape_entire hp hr,?_⟩
  dsimp only
  rw [← hp.shape_density hr,hp.series_eq]
  obtain ⟨hl,hf,hJ⟩ := hp.1.optimizer_law ha
  refine ⟨hl,hf,hJ,fun ν hn ↦ ?_⟩
  rw [hp.minimum_eq ha]
  exact hp.solution ha hn

end Entire

end MathPapers.OneSidedSmoothing
