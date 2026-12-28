-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Li's derivative at one

The substitution s = (1-z)⁻¹ sends d/dz to s² d/ds. Iterating this
identity only needs the product rule for the linear factor s.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology MathPapers.MertensFareyLi TauCeti.LFunctions

private lemma deriv_iterate {f : ℂ → ℂ} {s : ℂ} (h : AnalyticAt ℂ f s) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f s) s := by
  rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
  exact (h.iterated_deriv n).differentiableAt.hasDerivAt

private lemma mul_variable {f : ℂ → ℂ} {s : ℂ} (h : AnalyticAt ℂ f s) (n : ℕ) :
    iteratedDeriv (n+1) (fun u ↦ u * f u) s =
      s * iteratedDeriv (n+1) f s + ((n : ℂ) + 1) * iteratedDeriv n f s := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero,
      ((hasDerivAt_id' s).fun_mul h.differentiableAt.hasDerivAt).deriv]
    simp [add_comm]
  | succ n ih =>
    have he : iteratedDeriv (n+1) (fun u ↦ u * f u) =ᶠ[𝓝 s]
        fun t ↦ t * iteratedDeriv (n+1) f t + ((n : ℂ) + 1) * iteratedDeriv n f t :=
      h.eventually_analyticAt.mono fun _ ht ↦ ih ht
    have hd := ((hasDerivAt_id' s).fun_mul (deriv_iterate h (n+1))).fun_add
      ((deriv_iterate h n).const_mul ((n : ℂ) + 1))
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv]
    push_cast
    ring

private lemma subst_deriv {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt (fun t : ℂ ↦ (1-t)⁻¹) ((1-z)⁻¹ ^ 2) z := by
  simpa only [neg_neg, one_div, inv_pow] using ((hasDerivAt_id' z).const_sub 1).fun_inv hz

/-- All orders of the fractional linear substitution, at any regular point. -/
theorem iteratedDeriv_substitution {f : ℂ → ℂ} {z : ℂ} (hz : 1 - z ≠ 0)
    (hf : AnalyticAt ℂ f ((1-z)⁻¹)) (n : ℕ) :
    iteratedDeriv (n+1) (fun t : ℂ ↦ f ((1-t)⁻¹)) z =
      (1-z)⁻¹ ^ (n+2) * iteratedDeriv (n+1) (fun s ↦ s^n * f s) ((1-z)⁻¹) := by
  induction n generalizing z with
  | zero =>
    have hd := hf.differentiableAt.hasDerivAt.comp z (subst_deriv hz)
    simpa only [Nat.zero_add, iteratedDeriv_one, pow_zero, one_mul, Function.comp_def] using
      hd.deriv.trans (mul_comm _ _)
  | succ n ih =>
    let g : ℂ → ℂ := fun s ↦ s^n * f s
    have hg : AnalyticAt ℂ g ((1-z)⁻¹) := (analyticAt_id.fun_pow n).fun_mul hf
    have ds := subst_deriv hz
    have he : iteratedDeriv (n+1) (fun t : ℂ ↦ f ((1-t)⁻¹)) =ᶠ[𝓝 z]
        fun t ↦ (1-t)⁻¹ ^ (n+2) * iteratedDeriv (n+1) g ((1-t)⁻¹) := by
      filter_upwards [(continuousAt_const.sub (continuousAt_id' z)).eventually_ne hz,
        ds.continuousAt.eventually hf.eventually_analyticAt] with t ht ht'
      exact ih ht ht'
    have hd := (ds.fun_pow (n+2)).fun_mul ((deriv_iterate hg (n+1)).comp z ds)
    simp only [Function.comp_def] at hd
    have hpow : (fun s ↦ s^(n+1) * f s) = (fun s ↦ s * g s) := by
      ext s
      simp only [g, pow_succ]
      ring
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, hpow, mul_variable hg (n+1)]
    rw [show n + 2 - 1 = n+1 by omega]
    push_cast
    ring

/-- Li's original normalization, with the entire completion twice Riemann's ξ. -/
theorem liCoeff_eq_derivative_at_one (n : ℕ) :
    (liCoeff (n+1) : ℂ) =
      iteratedDeriv (n+1) (fun s ↦ s^n * Complex.log (zetaEntireCompletion s)) 1 /
        (n.factorial : ℂ) := by
  let f : ℂ → ℂ := fun s ↦ Complex.log (zetaEntireCompletion s)
  have hX := differentiable_zetaEntireCompletion
  have h1 : zetaEntireCompletion 1 ∈ Complex.slitPlane := by
    rw [zetaEntireCompletion_one]
    exact Complex.one_mem_slitPlane
  have h0 : 1 - (0 : ℂ) ≠ 0 := by simp
  have hf : AnalyticAt ℂ f ((1-(0 : ℂ))⁻¹) := by
    rw [sub_zero, inv_one]
    exact (hX.analyticAt 1).clog h1
  have hs : ∀ᶠ z : ℂ in 𝓝 0, zetaEntireCompletion ((1-z)⁻¹) ∈ Complex.slitPlane := by
    have hmem : ∀ᶠ s in 𝓝 ((1-(0 : ℂ))⁻¹), zetaEntireCompletion s ∈ Complex.slitPlane := by
      rw [sub_zero, inv_one]
      exact (hX 1).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
    exact (subst_deriv h0).continuousAt.eventually hmem
  have he : liGeneratingFun =ᶠ[𝓝 (0 : ℂ)] deriv (fun z : ℂ ↦ f ((1-z)⁻¹)) := by
    filter_upwards [hs, (continuousAt_const.sub (continuousAt_id' 0)).eventually_ne h0] with z h hz
    have hd := (((hX _).hasDerivAt.clog h).comp z (subst_deriv hz)).deriv
    simpa only [liGeneratingFun, f, Function.comp_def, logDeriv_apply, mul_comm] using hd.symm
  rw [liCoeff_succ_eq_iteratedDeriv, he.iteratedDeriv_eq n, ← iteratedDeriv_succ',
    iteratedDeriv_substitution h0 hf, sub_zero, inv_one, one_pow, one_mul]

end PolynomialLi
