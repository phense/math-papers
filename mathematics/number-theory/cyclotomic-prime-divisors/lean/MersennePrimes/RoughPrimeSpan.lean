module

public import MersennePrimes.PrimeRecipLimit
import Mathlib.Tactic

/-! Uniform harmonic estimates for primes in an interval above a power of the scale. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem mertens_interval {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∀ U : ℝ, V ≤ U → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ V < p ∧ (p:ℝ) ≤ U) →
      (∑ p ∈ S, 1/(p:ℝ)) ≤ log (log U)-log (log V)+ε := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (EulerProduct.tendsto_mertensSecondSum_sub_log_log.eventually
    (Metric.ball_mem_nhds _ (half_pos he)))
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (0:ℝ)] with V hv hv0 U hu S hS
  have hs : Nat.primesLE ⌊V⌋₊ ⊆ Nat.primesLE ⌊U⌋₊ := Nat.primesLE_mono (Nat.floor_mono hu)
  have ht : S ⊆ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊V⌋₊ := by
    intro p hp
    obtain ⟨hp,hl,hr⟩ := hS p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hr,hp⟩,
      fun h ↦ hl.not_ge ((Nat.le_floor_iff hv0).mp (Nat.mem_primesLE.mp h).1)⟩
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ by positivity)).trans ?_
  have h₁ := hB V hv
  have h₂ := hB U (hv.trans hu)
  simp only [Real.dist_eq,EulerProduct.mertensSecondSum_eq] at h₁ h₂
  rw [sum_sdiff_eq_sub hs]
  linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]

theorem primeSpan_uniform {η t ε : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ V : ℝ, X^η ≤ V → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ V < p ∧ (p:ℝ) ≤ V*X^t) →
        (∑ p ∈ S, 1/(p:ℝ)) ≤ t/η+ε := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (mertens_interval he)
  filter_upwards [(tendsto_rpow_atTop hη).eventually (eventually_ge_atTop B),
    eventually_gt_atTop 1] with X hb hx V hv S hS
  have hx0 := zero_lt_one.trans hx
  have hv1 := (Real.one_lt_rpow hx hη).trans_le hv
  have hv0 := zero_lt_one.trans hv1
  have hl := log_pos hv1
  have hlx := log_pos hx
  have hv' : V ≤ V*X^t := le_mul_of_one_le_right hv0.le (one_le_rpow hx.le ht)
  refine (hB V (hb.trans hv) _ hv' S hS).trans (add_le_add_left ?_ _)
  have h₁ := log_le_log (by positivity) hv
  rw [log_rpow hx0] at h₁
  rw [← log_div (log_pos (hv1.trans_le hv')).ne' hl.ne',log_mul hv0.ne'
    (by positivity),log_rpow hx0]
  have h₂ : 0 < log V + t*log X := by positivity
  refine (log_le_sub_one_of_pos (div_pos h₂ hl)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hl]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ ht]

end MersennePrimes
