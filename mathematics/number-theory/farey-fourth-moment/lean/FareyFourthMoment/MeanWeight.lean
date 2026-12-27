-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.MeanInterval
import Mathlib.Tactic

/-!
# Integrating the polynomial with the weight from the Perron kernel
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Filter Set

def weighted (a : ℕ → ℝ) (N : ℕ) (σ t : ℝ) :=
  ‖poly a N (line σ t)‖ / (1 + |t|)

def cost (a : ℕ → ℝ) (N : ℕ) (σ T : ℝ) :=
  ∫ t in Icc (-T) T, weighted a N σ t

variable {a : ℕ → ℝ} {N : ℕ} {σ B T R : ℝ}

theorem continuous_weighted (a : ℕ → ℝ) (N : ℕ) (σ : ℝ) :
    Continuous (weighted a N σ) :=
  (poly_cont a N σ).norm.div (by fun_prop) fun _ ↦ by positivity

theorem cost_mono (a : ℕ → ℝ) (N : ℕ) (σ : ℝ) (h : T ≤ R) :
    cost a N σ T ≤ cost a N σ R := by
  refine setIntegral_mono_set (continuous_weighted a N σ).integrableOn_Icc
    (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ht ↦ Icc_subset_Icc
      (neg_le_neg h) h ht)
  exact div_nonneg (norm_nonneg _) (by positivity)

theorem Bound.cost_one (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1) :
    cost a N σ 1 ≤ firstConst σ * Real.sqrt B := by
  refine le_trans ?_ ((h.mean_interval hs hs' le_rfl).trans_eq (mul_one _))
  refine setIntegral_mono_on (continuous_weighted a N σ).integrableOn_Icc
    (poly_cont a N σ).norm.integrableOn_Icc measurableSet_Icc ?_
  exact fun t _ ↦ div_le_self (norm_nonneg _) (by simp)

theorem Bound.cost_double (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1) (ht : 1 ≤ T) :
    cost a N σ (2*T) ≤ cost a N σ T + 2 * (firstConst σ * Real.sqrt B) := by
  have ht0 := zero_lt_one.trans_le ht
  have hi : IntegrableOn ((Icc (-T) T).indicator (weighted a N σ)) (Icc (-(2*T)) (2*T)) :=
    (continuous_weighted a N σ).integrableOn_Icc.indicator measurableSet_Icc
  have hj : IntegrableOn (fun t ↦ ‖poly a N (line σ t)‖ / T) (Icc (-(2*T)) (2*T)) :=
    ((poly_cont a N σ).norm.div_const T).integrableOn_Icc
  have hu : Icc (-T) T ⊆ Icc (-(2*T)) (2*T) := Icc_subset_Icc (by linarith) (by linarith)
  refine (setIntegral_mono_on (continuous_weighted a N σ).integrableOn_Icc (hi.add hj)
    measurableSet_Icc ?_).trans ?_
  · intro t _
    rw [Pi.add_apply]
    by_cases hmem : t ∈ Icc (-T) T
    · rw [indicator_of_mem hmem]
      exact le_add_of_nonneg_right (by positivity)
    · rw [indicator_of_notMem hmem,zero_add]
      have hlt : T < |t| := lt_of_not_ge (fun hh ↦ hmem (abs_le.mp hh))
      exact div_le_div_of_nonneg_left (norm_nonneg _) ht0 (by linarith)
  · rw [integral_add' hi hj,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hu,
      integral_div]
    refine add_le_add (le_refl _) ((div_le_iff₀ ht0).mpr ?_)
    exact (h.mean_interval hs hs' (by linarith : 1 ≤ 2*T)).trans_eq (by ring)

theorem Bound.cost_pow (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1) (j : ℕ) :
    cost a N σ (2^j) ≤ (1+2*(j:ℝ))*(firstConst σ * Real.sqrt B) := by
  induction j with
  | zero => simpa using h.cost_one hs hs'
  | succ j ih =>
    rw [pow_succ',Nat.cast_succ]
    exact (h.cost_double hs hs' (one_le_pow₀ (by norm_num))).trans
      ((add_le_add ih le_rfl).trans_eq (by ring))

def weightedConst (σ δ : ℝ) := (3+2/(δ*Real.log 2))*firstConst σ

theorem weightedConst_pos (σ : ℝ) {δ : ℝ} (hd : 0 < δ) : 0 < weightedConst σ δ := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc := firstConst_pos σ
  unfold weightedConst
  positivity

theorem Bound.cost_le (h : Bound a N B) (hs : 1/2 < σ) (hs' : σ ≤ 1)
    (ht : 1 ≤ T) {δ : ℝ} (hd : 0 < δ) :
    cost a N σ T ≤ weightedConst σ δ * Real.sqrt B * T^δ := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht0 := zero_lt_one.trans_le ht
  have hh := Real.log_le_log (by positivity) hj
  rw [Real.log_pow] at hh
  have hu : (j:ℝ) ≤ T^δ/(δ*Real.log 2) := by
    rw [le_div_iff₀ (by positivity),mul_comm δ,← mul_assoc]
    exact (le_div_iff₀ hd).mp (hh.trans (Real.log_le_rpow_div ht0.le hd))
  have he : 1+2*((j+1:ℕ):ℝ) ≤ (3+2/(δ*Real.log 2))*T^δ := by
    push_cast
    rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
    linarith only [Real.one_le_rpow ht hd.le,hu]
  have hc := firstConst_pos σ
  refine (cost_mono a N σ hj'.le).trans ((h.cost_pow hs hs' (j+1)).trans ?_)
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by unfold weightedConst; ring)

end FareyFourthMoment.Prefix
