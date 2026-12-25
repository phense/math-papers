module

public import MersennePrimes.AuriPool
public import MersennePrimes.RoughTotient
import Mathlib.Tactic

/-! Obtain the totient margin and the roughness condition for the two factors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem four_odd_totient {n : ℕ} (h : Odd n) :
    (4*n).totient = 2*n.totient := by
  rw [Nat.totient_mul (show Nat.Coprime 4 n from h.coprime_two_left.pow_left 2),
    show Nat.totient 4 = 2 by decide]

theorem five_totient {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ roughParts η X, Odd n → X^β ≤ n →
      n+4 ≤ (4*n).totient := by
  filter_upwards [roughParts_totient hη (by norm_num : (0:ℝ) < 1/4),
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop 8)] with X he hx n hn ho hb
  rw [four_odd_totient ho]
  have hi : (n:ℝ)+4 ≤ 2*n.totient := by linarith [he n hn]
  exact_mod_cast hi

theorem five_rough {η X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ roughParts η X) :
    auriRough (fiveBits η X) n := by
  intro p hp hd
  have hh := ((mem_roughParts hx).mp hn).2.2.2 p hp hd
  have he : 2*(fiveBits η X:ℝ) ≤ p := by
    unfold fiveBits
    linarith [Nat.floor_le (by positivity : 0 ≤ X^η/2)]
  exact_mod_cast he

end MersennePrimes
