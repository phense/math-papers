module

public import MersennePrimes.JointMean
public import MersennePrimes.JointDepth
import Mathlib.Tactic

/-! The tail of the inverse-square sum gains a full logarithm before any order restriction. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def jointTail (x : ℝ) :=
  Ioc ⌊jointDepth x⌋₊ ⌊(jointDepth x)^2⌋₊

theorem mem_jointTail {x : ℝ} (hx : 1 ≤ x) {m : ℕ} :
    m ∈ jointTail x ↔ jointDepth x < m ∧ (m:ℝ) ≤ (jointDepth x)^2 := by
  rw [jointTail,mem_Ioc,Nat.floor_lt (zero_le_one.trans (jointDepth_range hx).1),
    Nat.le_floor_iff (sq_nonneg _)]

theorem jointDepth_log :
    ∀ᶠ x : ℝ in atTop, (log x)^2 ≤ jointDepth x := by
  have he := (isLittleO_log_rpow_rpow_atTop 2 jointSlice_range.1).bound zero_lt_one
  filter_upwards [he,eventually_gt_atTop 1] with x h hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_two] at h
  exact h

theorem jointTail_weight (ht : JointMean) :
    ∀ᶠ x : ℝ in atTop, ∑ m ∈ jointTail x, (jointRatio m)^2/(m:ℝ)^2 ≤ 24/log x := by
  filter_upwards [jointDepth_log,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x he hx hl
  have hx₀ := zero_lt_one.trans hx
  have hv := log_pos hx
  have hz := (jointDepth_range hx.le).1
  have hz₀ := zero_lt_one.trans_le hz
  let K := ⌊(jointDepth x)^2⌋₊
  have hk : 1 ≤ K := Nat.le_floor (by simpa using one_le_pow₀ (n := 2) hz :
    ((1:ℕ):ℝ) ≤ (jointDepth x)^2)
  have hK : (K:ℝ) ≤ x := by
    refine (Nat.floor_le (sq_nonneg _)).trans ?_
    rw [jointDepth,← Real.rpow_mul_natCast hx₀.le]
    exact rpow_le_self_of_one_le hx.le (by norm_num [jointSlice,jointLoss])
  have hs : jointTail x ⊆ Icc 1 K := fun m hm ↦
    mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2⟩
  apply (mul_le_mul_iff_left₀ hz₀).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ m ∈ jointTail x, (jointRatio m)^2/m := by
      refine sum_le_sum fun m hm ↦ ?_
      have hh := ((mem_jointTail hx.le).mp hm).1
      have hm₀ := hz₀.trans hh
      refine (mul_le_mul_of_nonneg_left hh.le (by positivity :
        0 ≤ (jointRatio m)^2/(m:ℝ)^2)).trans_eq ?_
      field_simp
    _ ≤ ∑ m ∈ Icc 1 K, (jointRatio m)^2/m :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
    _ ≤ 12*(log K+1) := jointMean_inv ht hk
    _ ≤ 24*log x := by linarith [log_le_log (Nat.cast_pos.mpr hk) hK]
    _ ≤ 24/log x*jointDepth x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv]
      nlinarith

end MersennePrimes
