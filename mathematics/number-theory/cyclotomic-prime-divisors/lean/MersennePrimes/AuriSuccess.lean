module

public import MersennePrimes.AuriTotient
import Mathlib.Tactic

/-! Three distinct primes at every surviving first index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem five_pool_three {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ q ∈ fivePool η δ X,
      3 ≤ (Nat.cyclotomicEval (4*oddQuarterOrder q) 2).primeFactors.card := by
  filter_upwards [five_bits_large hη,five_totient hη (by positivity : 0 < 1/2+δ),
    (tendsto_rpow_atTop (half_pos hd)).eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (16:ℝ)] with X hb ht h4 hx q hq
  have hx0 : 0 ≤ X := by linarith
  have hx8 : 8 ≤ X := by linarith
  have hg := five_pool_gap hq
  have hc := five_gap_clean hg
  obtain ⟨hl,hu,hn,ho,hd,hm,_,hz⟩ := five_gap_order hx h4 hg
  obtain ⟨hp,_,hr,h8,_⟩ := five_quarter hx8 (mem_filter.mp hc).1
  obtain ⟨hb,hb',hbig⟩ := hb
  have h3 : 3 ≤ X^η := by
    have hh : (3:ℝ) ≤ fiveBits η X := by exact_mod_cast hb
    linarith
  refine auri_three_factors ho hn ((mem_roughParts hx0).mp hm).2.2.1
    (ht _ hm ho hl.le) (five_rough hx0 hm) hb ?_ hp h8 (five_mod_three hx8 h3 hc)
    hz.dvd_cyclotomicEval ?_ (fun _ hw ↦ five_proper_cap hx8 hc hd hw)
    (Finset.mem_sdiff.mp hq).2
  · exact_mod_cast (show 8*((oddQuarterOrder q:ℝ)+2) < (2:ℝ)^(fiveBits η X) by linarith)
  · exact_mod_cast (show (q:ℝ) < (2:ℝ)^(fiveBits η X) by linarith)

end MersennePrimes
