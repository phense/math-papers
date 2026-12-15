module

public import SignedAbelRemainder.LogPolynomial
public import SignedAbelRemainder.Signs
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The nonterminating pole and zero hierarchies -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

def poleLayer (j : ℕ) (r : ℝ) (k : ℕ) (u : ℝ) := (j:ℝ)^k * I r j u

theorem pole_hierarchy {j : ℕ} (hj : 0 < j) :
    EndpointExpansion (speed j) (poleLayer j) (fun k _ ↦ (j:ℝ)^(k+1)) := by
  refine ⟨fun _ ↦ continuous_const,fun r k ↦ ?_,fun r k u hu ↦ ?_⟩
  · refine ((I_endpoint hj r).const_mul_left ((j:ℝ)^k)).congr' ?_ .rfl
    filter_upwards with u
    unfold poleLayer
    ring
  · rw [poleLayer,poleLayer,I_parts hj r hu]
    ring

def zeroLayer (r : ℝ) (k : ℕ) := action r (B k)

def higherWave (k : ℕ) (z : K) : ℝ := (∑' i, amp k i * coord (1,i) z).re

lemma higher_cont (rh : RiemannHypothesis) (k : ℕ) : Continuous (higherWave k) :=
  Complex.continuous_re.comp
    (continuous_tsum (fun _ ↦ continuous_const.mul (coord_cont _)) (amp_summable rh k)
      (fun _ _ ↦ by rw [norm_mul,coord_norm,mul_one]))

lemma higher_orbit (k : ℕ) (u : ℝ) : higherWave k (orbit u) = A k u := by
  simp [higherWave,coord_scaled,A,speed]

lemma zero_edge (rh : RiemannHypothesis) (r : ℝ) (k : ℕ) (u : ℝ) :
    B k u * wt r u = scale (speed 2) r u * higherWave k (orbit u) := by
  rw [higher_orbit]
  simpa only [show speed 1 = 1 by norm_num [speed],one_mul,Nat.mul_one] using B_scaled rh k 1 r u

theorem zero_hierarchy (rh : RiemannHypothesis) :
    EndpointExpansion (speed 2) zeroLayer higherWave := by
  refine ⟨higher_cont rh,fun r k ↦ ?_,fun r k u hu ↦ ?_⟩
  · have h := integrated_B rh k (show 0 < 1 by decide) (r+1)
    simp only [show speed 1 = 1 by norm_num [speed],one_mul,Nat.mul_one] at h
    refine ((h.const_mul_left r).sub (const_scale (speed_pos (by decide)) _
      (B k b * wt r b))).congr' ?_ .rfl
    filter_upwards with u
    rw [zeroLayer,action,zero_edge rh r k u]
    ring
  · have h : action (r+1) (B (k+1)) u = weighted (r+1) (B k) u :=
      action_deriv hu (B_cont rh _).continuousOn
        (fun v _ ↦ (B_succ_deriv rh k v).hasDerivWithinAt)
        (fun _ _ ↦ (B_cont rh _).intervalIntegrable _ _) _
    rw [zeroLayer,zeroLayer,h,action,zero_edge rh,zero_edge rh]

lemma B_nonzero (rh : RiemannHypothesis) (k : ℕ) : B k ≠ 0 := by
  induction k with
  | zero =>
    intro h
    obtain ⟨z,hz⟩ := observable_nonzero rh (show 2 ≤ 2 by decide)
      (by rw [coeff_two]; norm_num)
    have he : observable 2 = 0 := by
      apply orbit_dense.equalizer (observable_cont rh _) continuous_const
      funext t
      have hh := B_eq rh 0 t
      rw [h,Pi.zero_apply] at hh
      have ht := (mul_eq_zero.mp hh.symm).resolve_left (exp_pos _).ne'
      rw [Function.comp_apply,observable_orbit,square_model,ht,neg_zero]
      rfl
    exact hz (congrFun he z)
  | succ k ih =>
    intro h
    apply ih
    funext u
    have he := B_succ_deriv rh k u
    rw [h] at he
    exact he.unique (hasDerivAt_const _ _)

lemma higher_nonzero (rh : RiemannHypothesis) (k : ℕ) : ∃ z, higherWave k z ≠ 0 := by
  by_contra! h
  apply B_nonzero rh k
  funext u
  rw [B_eq rh,← higher_orbit,h,mul_zero]
  rfl

lemma combined_nonzero (rh : RiemannHypothesis) (k : ℕ) :
    ∃ z, (2:ℝ)^(k+1) + higherWave k z ≠ 0 := by
  refine ⟨orbit 0,?_⟩
  rw [higher_orbit]
  have hw := (abs_le.mp (A_bound rh k 0)).1
  have hk : 1 ≤ (2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
  linarith [Complex.ramanujanTau_lt]

end
end MathPapers.SignedAbel
