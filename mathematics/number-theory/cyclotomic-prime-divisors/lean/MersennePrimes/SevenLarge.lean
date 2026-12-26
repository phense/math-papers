module

public import MersennePrimes.SevenOrder
public import MersennePrimes.DivisorTests
public import MersennePrimes.MissProduct
import Mathlib.Tactic

/-! Controlling all the large factors of the half predecessor at once. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem large_divisors_card {η X : ℝ} (hη : 0 < η) (hx : 1 < X) {n : ℕ}
    (hn : 0 < n) (hu : (n:ℝ) ≤ X) {T : Finset ℕ}
    (ht : ∀ l ∈ T, l.Prime ∧ l ∣ n ∧ X^η < l) : T.card ≤ ⌊1/η⌋₊ := by
  have hx0 := zero_lt_one.trans hx
  have hp := log_pos hx
  have hh : (T.card:ℝ)*(η*log X) ≤ log X := by
    refine le_trans ?_ ((divisors_log_sum hn (S := T) fun l hl ↦
      ⟨(ht l hl).1,(ht l hl).2.1⟩).trans (log_le_log (by positivity) hu))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro l hl
    rw [← Real.log_rpow hx0]
    exact (log_lt_log (by positivity) (ht l hl).2.2).le
  apply Nat.le_floor
  rw [le_div_iff₀ hη]
  exact le_of_mul_le_mul_right (by simpa only [one_mul,mul_assoc] using hh) hp

theorem seven_odd_factor {n l : ℕ} (hn : n%4 = 3) (hl : l ∈ n.primeFactors) : 3 ≤ l := by
  have hp := (Nat.prime_of_mem_primeFactors hl).two_le
  have hd := Nat.dvd_of_mem_primeFactors hl
  by_contra! h
  have : l = 2 := by omega
  subst l
  omega

theorem seven_large {η X : ℝ} (hη : 0 < η) (hx : 8 ≤ X) {q : ℕ}
    (h : q ∈ sevenDyad X) :
    (q/2).primeFactors.card ≤ ⌊1/η⌋₊ +
      ((sevenTests (X^η)).filter fun l ↦ l ∣ q-1).card := by
  obtain ⟨_,hu,h3,he,_⟩ := seven_half hx h
  let T := (sevenTests (X^η)).filter fun l ↦ l ∣ q-1
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
    (large_divisors_card hη (by linarith) (by omega : 0 < q/2) hu.le (T := (q/2).primeFactors \ T) ?_) _)
  intro l hl
  obtain ⟨hl,ht⟩ := Finset.mem_sdiff.mp hl
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
  refine ⟨hp,hd,lt_of_not_ge fun h' ↦ ht (mem_filter.mpr ⟨?_,?_⟩)⟩
  · have hx0 : 0 < X := by linarith
    exact (mem_sevenTests (by positivity)).mpr ⟨hp,seven_odd_factor h3 hl,h'⟩
  · exact hd.trans (show q/2 ∣ q-1 from ⟨2,by omega⟩)

theorem seven_order_discount {η X s : ℝ} (hη : 0 < η) (hx : 8 ≤ X) (hs : 0 ≤ s)
    (hs' : s ≤ 1) {q : ℕ} (h : q ∈ sevenDyad X) :
    s^⌊1/η⌋₊ * divisorDiscount s (sevenTests (X^η)) q ≤ orderDiscount s q := by
  obtain ⟨hp,_,_,hr⟩ := (mem_sevenDyad (by linarith : 0 ≤ X)).mp h
  obtain ⟨_,h3,_,_,hd⟩ := seven_order hp hr
  have hh := Nat.primeFactors_mono hd (by omega : q/2 ≠ 0)
  rw [divisorDiscount,← pow_add]
  exact pow_le_pow_of_le_one hs hs' ((card_le_card hh).trans (seven_large hη hx h))

end MersennePrimes
