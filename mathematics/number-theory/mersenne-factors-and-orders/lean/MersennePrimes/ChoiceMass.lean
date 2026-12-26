module

public import MersennePrimes.KummerInputs
import Mathlib.Tactic

/-! Control harmonic blocks and the product for the integer sieve. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem primeHarmonic_block (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, ∀ v : ℝ, 1 < v → ∀ D : Finset ℕ,
      (∀ p ∈ D, p.Prime ∧ v < p ∧ (p:ℝ) ≤ v^2) → ∑ p ∈ D, 1/(p:ℝ) ≤ C := by
  obtain ⟨M,hm⟩ := hh
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hm
  let L := ∑ p ∈ Nat.primesLE ⌊Y^2⌋₊, 1/(p:ℝ)
  refine ⟨max L (log 2+2),fun v hv D hD ↦ ?_⟩
  have hv0 := zero_lt_one.trans hv
  by_cases hy : Y ≤ v
  · have hs : Nat.primesLE ⌊v⌋₊ ⊆ Nat.primesLE ⌊v^2⌋₊ :=
      Nat.primesLE_mono (Nat.floor_mono (by nlinarith))
    have ht : D ⊆ Nat.primesLE ⌊v^2⌋₊ \ Nat.primesLE ⌊v⌋₊ := by
      intro p hp
      obtain ⟨hp,hl,hr⟩ := hD p hp
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hr,hp⟩,
        fun h ↦ hl.not_ge ((Nat.le_floor_iff hv0.le).mp (Nat.mem_primesLE.mp h).1)⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ by positivity))
      (le_trans ?_ (le_max_right _ _))
    have h₁ := (abs_le.mp (hY v hy)).1
    have h₂ := (abs_le.mp (hY (v^2) (by nlinarith))).2
    rw [Real.log_pow] at h₂
    norm_num only [Nat.cast_ofNat] at h₂
    rw [log_mul (by norm_num) (log_pos hv).ne'] at h₂
    rw [sum_sdiff_eq_sub hs]
    linarith
  refine le_trans ?_ (le_max_left _ _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro p hp
  obtain ⟨hp,_,hu⟩ := hD p hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu.trans (by nlinarith)),hp⟩

theorem primeHarmonic_product (hh : PrimeHarmonicEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1-1/(p:ℝ)) ≤ C/log z := by
  obtain ⟨M,hm⟩ := hh
  refine ⟨exp (1-M),exp_pos _,?_⟩
  filter_upwards [hm,eventually_gt_atTop 1] with z h hz
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, exp (-(1/(p:ℝ))) := by
      refine prod_le_prod₀ ?_ fun p _ ↦ by linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]
      intro p hp
      have h₁ : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
      exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
    _ ≤ _ := by
      rw [← Real.exp_sum,sum_neg_distrib]
      refine (exp_le_exp.mpr (show _ ≤ 1-M-log (log z) from ?_)).trans_eq (by
        rw [exp_sub,exp_log (log_pos hz)])
      linarith [(abs_le.mp h).1]

end MersennePrimes
