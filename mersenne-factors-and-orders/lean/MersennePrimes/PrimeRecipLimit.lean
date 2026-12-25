module

public import MersennePrimes.PrimeAbel
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Tactic

/-! The harmonic effect of a prime-density-zero set at a quadratic cutoff. -/

public section
noncomputable section
namespace MersennePrimes
open Filter Finset Topology Real

theorem loglog_nat_atTop : Tendsto (fun n : ℕ ↦ log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem mertens_square_shift :
    Tendsto (fun n : ℕ ↦ (∑ q ∈ Nat.primesLE (n^2), 1/(q:ℝ)) - log (log n)) atTop
      (𝓝 (EulerProduct.meisselMertensConstant + log 2)) := by
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^2) atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply ((EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp ht).add_const (log 2)).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hh : (1:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply,EulerProduct.mertensSecondSum_eq,
    show ⌊(n:ℝ)^2⌋₊ = n^2 by rw [← Nat.cast_pow,Nat.floor_natCast],log_pow,Nat.cast_ofNat,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (log_pos hh).ne']
  ring

theorem small_by_prime_recip {S : Set ℕ} (hS : PaperLib.Nat.HasRelativePrimeDensity S 0)
    {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) (C : ℝ)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ primeRecip S (n^2) + C) :
    Tendsto (fun n ↦ f n / log (log n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun ε hε ↦ ?_⟩
  · filter_upwards [loglog_nat_atTop.eventually (eventually_ge_atTop 0)] with n hn
    exact hb.trans_le (div_nonneg (hf n) hn)
  obtain ⟨A,hA⟩ := zero_density_recip hS (by positivity : 0 < ε/2)
  have ht := ((mertens_square_shift.const_mul (ε/2)).add_const (A+C)).div_atTop loglog_nat_atTop
  filter_upwards [hu,ht.eventually (gt_mem_nhds (half_pos hε)),
    loglog_nat_atTop.eventually (eventually_gt_atTop 0)] with n hn h hpos
  have hz : (ε/2*((∑ q ∈ Nat.primesLE (n^2), 1/(q:ℝ)) - log (log n)) + (A+C)) / log (log n) <
      ε/2 := h
  rw [div_lt_iff₀ hpos] at hz ⊢
  linarith [hA (n^2)]

theorem zero_density_square {S : Set ℕ} (hS : PaperLib.Nat.HasRelativePrimeDensity S 0) :
    Tendsto (fun n : ℕ ↦ primeRecip S (n^2) / log (log n)) atTop (𝓝 0) :=
  small_by_prime_recip hS (f := fun n ↦ primeRecip S (n^2))
    (fun _ ↦ sum_nonneg fun _ _ ↦ by positivity) 0 (Eventually.of_forall fun _ ↦ by simp)

end MersennePrimes
