-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.EndpointStability

/-!
# Sampling the terminal modulus at shifted geometric nodes

The last dimensionless node is n. The price bound controls the first
interval. The shifted left sum bounds the error in terms of the observed
right sum itself, whose magnitude is at most 1 + log n.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace MathPapers.FiniteBandFourierOptimization.Cutoff

open Plane

variable {a T : ℝ} {n k : ℕ} {r : ℕ → ℝ}

def ratio (n : ℕ) := exp (log ((n:ℝ)+1)/n)

def node (n k : ℕ) := (ratio n)^k-1

theorem ratio_gt (hn : 0 < n) : 1 < ratio n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact one_lt_exp_iff.mpr (div_pos (log_pos (by linarith)) hp)

theorem node_end (hn : 0 < n) : node n n = n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [node,ratio,← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne',exp_log (by positivity),
    add_sub_cancel_right]

theorem node_pos (hn : 0 < n) (hk : 0 < k) : 0 < node n k :=
  sub_pos.mpr (one_lt_pow₀ (ratio_gt hn) hk.ne')

theorem node_step (n k : ℕ) :
    node n (k+2)-node n (k+1) = ratio n * (node n (k+1)-node n k) := by
  simp only [node,pow_succ]
  ring

theorem node_increases (hn : 0 < n) (k : ℕ) : node n k < node n (k+1) := by
  have hp := ratio_gt hn
  exact sub_lt_sub_right (pow_lt_pow_right₀ hp (Nat.lt_succ_self k)) _

theorem ratio_bound (hn : 0 < n) : ratio n - 1 ≤ 2*log ((n:ℝ)+1)/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := ratio_gt hn
  have hh : ratio n ≤ 2 := by
    have hu : (n:ℝ)+1 ≤ 2^n := by
      exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
    have hv := log_le_log (by positivity) hu
    rw [log_pow] at hv
    have he := (div_le_iff₀' hp).mpr hv
    exact (exp_le_exp.mpr he).trans_eq (exp_log (by norm_num))
  have hr := one_pos.trans h
  have he := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at he
  have hb := mul_le_mul_of_nonneg_left he hr.le
  rw [mul_sub,mul_inv_cancel₀ hr.ne',mul_one] at hb
  have hl := mul_le_mul_of_nonneg_right hh (log_nonneg h.le)
  rw [show log (ratio n) = log ((n:ℝ)+1)/n by rw [ratio,log_exp]] at hb hl
  rw [mul_div_assoc]
  linarith only [hb,hl]

theorem adjusted_floor (ht : 1 ≤ T) : -1 ≤ relativeValue T + log T := by
  have hh := one_pos.trans_le ht
  obtain ⟨hi,he⟩ := terminal_tail one_pos
  have hs : Ioi T ⊆ Ioi 1 := Ioi_subset_Ioi ht
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 1)] (fun t ↦ terminal t / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    have hp := one_pos.trans (mem_Ioi.mp h)
    exact div_nonneg (terminal_range hp).1 hp.le
  have hu := setIntegral_mono_set hi hpos (Eventually.of_forall hs)
  rw [he,(terminal_tail hh).2,log_one] at hu
  linarith only [hu,(initial_bracket one_pos).1]

/-- Exact measurements only at the n positive cutoffs. -/
def GeometricData (r : ℕ → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ μ : Measure ℝ,
    Solves μ a (node n k/a) ∧ r k = ‖charFun μ (node n k/a)‖

theorem GeometricData.matches (data : GeometricData r n a) (ha : 0 < a) (hn : 0 < n)
    (hk : 1 ≤ k) (hu : k ≤ n) : r k = terminal (node n k) := by
  obtain ⟨μ,hm,he⟩ := data k hk hu
  have hh := hm.terminal_scaled ha (div_pos (node_pos hn hk) ha)
  rwa [mul_div_cancel₀ _ ha.ne',← he,eq_comm] at hh

theorem GeometricData.bracket (data : GeometricData r n a) (ha : 0 < a) (hn : 0 < n) :
    let S := rightSum (node n) r n
    ratio n*S - (ratio n-1) ≤ relativeValue n ∧ relativeValue n ≤ S := by
  have hb := progression_bracket (x:=node n) (by simp [node]) (fun _ ↦ node_pos hn)
    (node_step n) hn
  have hu : rightSum (node n) r n =
      rightSum (node n) (fun k ↦ terminal (node n k)) n := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [data.matches ha hn (Nat.succ_pos k) (Finset.mem_range.mp hk)]
  have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (node_increases hn n).le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (terminal_range (node_pos hn hn)).2.1)
      (node_pos hn hn).le)
  dsimp only at hb ⊢
  rw [← hu,show node n 1 = ratio n-1 by simp [node]] at hb
  rw [node_end hn] at hb he
  exact ⟨by linarith only [hb.1,he],hb.2⟩

def geometricError (n : ℕ) :=
  max ((2*log ((n:ℝ)+1)/n)*(2+log n)) (2*π/n)

theorem GeometricData.error (data : GeometricData r n a) (ha : 0 < a) (hn : 0 < n) :
    |log (n/a) + rightSum (node n) r n - (fullValue-log a)| ≤ geometricError n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := data.bracket ha hn
  obtain ⟨hf,hg⟩ := relative_error hp
  have hd := mul_le_mul_of_nonneg_left (show 1-rightSum (node n) r n ≤ 2+log n by
    linarith only [hu,adjusted_floor h1]) (sub_nonneg.mpr (ratio_gt hn).le)
  have he := hd.trans (mul_le_mul_of_nonneg_right (ratio_bound hn)
    (add_nonneg (by norm_num) (log_nonneg h1)))
  rw [log_div hp.ne' ha.ne',geometricError,abs_le]
  constructor
  · linarith only [hu,hg,le_max_right (2*log ((n:ℝ)+1)/n*(2+log n)) (2*π/n)]
  linarith only [hf,hl,he,le_max_left (2*log ((n:ℝ)+1)/n*(2+log n)) (2*π/n)]

/-- The extra contribution of approximate optimizers is the same right sum
with each measurement error bounded by the square root of the scaled gap. -/
theorem approximate_geometric {e : ℕ → ℝ} (ha : 0 < a) (hn : 0 < n)
    (data : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ ν : Measure ℝ,
      LawAt ν a ∧ r k = ‖charFun ν (node n k/a)‖ ∧
        ∀ {μ : Measure ℝ}, LawAt μ a →
          shortCost ν (node n k/a) ≤ shortCost μ (node n k/a) + e k) :
    |log (n/a) + rightSum (node n) r n - (fullValue-log a)| ≤ geometricError n +
      ∑ k ∈ Finset.range n, (node n (k+1)-node n k)*
        (√(4*node n (k+1)*e (k+1))/node n (k+1)) := by
  choose μ hμ using fun k : ℕ ↦ exists_solution ha (node n k/a)
  let s (k : ℕ) := ‖charFun (μ k) (node n k/a)‖
  have he : GeometricData s n a := fun k _ _ ↦ ⟨μ k,hμ k,rfl⟩
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      |r (k+1)-s (k+1)| ≤ √(4*node n (k+1)*e (k+1)) := by
    obtain ⟨ν,hν,hr,hc⟩ := data (k+1) (Nat.succ_pos k) (Finset.mem_range.mp hk)
    have ht := node_pos hn (Nat.succ_pos k)
    have hl := endpoint_stability hν (hμ _) ha (div_pos ht ha)
    rw [mul_div_cancel₀ _ ha.ne'] at hl
    rw [hr]
    exact abs_le_sqrt (hl.trans
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hc (hμ _).law)) (by positivity)))
  have heq : log (n/a) + rightSum (node n) r n - (fullValue-log a) =
      log (n/a) + rightSum (node n) s n - (fullValue-log a) +
        (rightSum (node n) r n-rightSum (node n) s n) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (he.error ha hn) ?_)
  unfold rightSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have ht := node_pos hn (Nat.succ_pos k)
  have hw := sub_pos.mpr (node_increases hn k)
  rw [← mul_sub,← sub_div,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hw,abs_div,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb k hk) ht.le) hw.le

end MathPapers.FiniteBandFourierOptimization.Cutoff
