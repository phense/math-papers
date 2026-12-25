module

public import MersennePrimes.RoughPairOrder
import Mathlib.Tactic

/-! Uniform lower bounds on the degree of the cyclotomic factor at a rough index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem roughParts_card_bound {η X : ℝ} (hη : 0 < η) (hx : 1 < X) {n : ℕ}
    (hn : n ∈ roughParts η X) : n.primeFactors.card ≤ ⌊1/η⌋₊ := by
  obtain ⟨hp,hu,_,hf⟩ := (mem_roughParts (zero_lt_one.trans hx).le).mp hn
  refine large_divisors_card hη hx hp hu fun p h ↦ ?_
  obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨hh,hd,hf p hh hd⟩

theorem freeThrough_totient {Z : ℝ} (hz : 1 ≤ Z) {n : ℕ} (h : freeThrough Z n) :
    (n:ℝ)*(1-(n.primeFactors.card:ℝ)/Z) ≤ n.totient := by
  have he : (n.totient:ℝ) = n*∏ p ∈ n.primeFactors, (1-1/(p:ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  have hz0 := zero_lt_one.trans_le hz
  have hu : 1/Z ≤ 1 := (div_le_one hz0).mpr hz
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ (1-1/Z)^n.primeFactors.card := by
      have hh := one_add_mul_le_pow (show -2 ≤ -(1/Z) by linarith) n.primeFactors.card
      rw [← sub_eq_add_neg] at hh
      exact le_trans (le_of_eq (by ring)) hh
    _ ≤ _ := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hu) fun p hp ↦ sub_le_sub_left ?_ _
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact one_div_le_one_div_of_le hz0 (h p hp hd).le

theorem roughParts_totient {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ roughParts η X, (n:ℝ)*(1-ε) ≤ n.totient := by
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hη).eventually
    (eventually_ge_atTop ((⌊1/η⌋₊:ℝ)/ε))] with X hx hh n hn
  have hz := one_le_rpow hx.le hη.le
  refine le_trans ?_ (freeThrough_totient hz
    ((mem_roughParts (zero_lt_one.trans hx).le).mp hn).2.2.2)
  rw [div_le_iff₀ he] at hh
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Nat.cast_nonneg _)
  rw [div_le_iff₀ (zero_lt_one.trans_le hz),mul_comm ε]
  exact (Nat.cast_le.mpr (roughParts_card_bound hη hx hn)).trans hh

end MersennePrimes
