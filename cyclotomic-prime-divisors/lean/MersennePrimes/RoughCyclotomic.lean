module

public import MersennePrimes.RoughTotient
public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy
import Mathlib.Tactic

/-! Cyclotomic values dominate a polynomial factor times any smaller exponential on rough indices. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem cyclotomic_mersenne_prime {p : ℕ} (hp : p.Prime) :
    Nat.cyclotomicEval p 2 = mersenne p := by
  have he := Nat.prod_cyclotomicEval_eq_pow_sub_one hp.pos (by decide : 1 ≤ (2:ℕ))
  rw [hp.prod_divisors,Nat.cyclotomicEval_one (by decide : 1 ≤ (2:ℕ)),show 2-1 = (1:ℕ) by decide,
    mul_one] at he
  exact he

theorem primitiveLayer_cyclotomic {q n : ℕ} (hn : 0 < n) (hq : q ∈ primitiveLayer n) :
    q ∣ Nat.cyclotomicEval n 2 := by
  obtain ⟨h,he⟩ := mem_filter.mp hq
  have ht := Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2:ℕ))
    hn (Nat.prime_of_mem_primeFactors h)
  exact (ht.mpr (by simpa only [Nat.cast_ofNat] using he)).dvd_cyclotomicEval

theorem rough_cyclotomic_large {η β θ : ℝ} (hη : 0 < η) (hβ : 0 < β) (ht : θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ roughParts η X, X^β ≤ n →
      2*X*(2:ℝ)^(θ*n) < Nat.cyclotomicEval n 2 := by
  let ε := (1-θ)/2
  have he : 0 < ε := by unfold ε; linarith
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hh := (isLittleO_log_rpow_atTop hβ).bound (by positivity : 0 < ε*log 2/2)
  filter_upwards [hh,roughParts_totient hη he,eventually_ge_atTop (8:ℝ)] with X h hφ hx n hn hb
  have hx0 : 0 < X := by linarith
  have hp := ((mem_roughParts hx0.le).mp hn).1
  have hx1 := log_pos (show 1 < X by linarith)
  rw [Real.norm_of_nonneg hx1.le,Real.norm_of_nonneg (by positivity)] at h
  have hi : log (8*X) ≤ ε*log 2*n := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num) hx,mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ ε*log 2)]
  refine lt_of_le_of_lt ?_ (Nat.two_pow_totient_div_four_lt_cyclotomicEval hp
    (by decide : 1 < (2:ℕ)))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),
    show 2*X*(2:ℝ)^(θ*n)*4 = (8*X)*2^(θ*n) by ring,
    ← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by norm_num : (0:ℝ)<2),log_pow]
  have he' : (n:ℝ)*(1-ε) = ε*n+θ*n := by unfold ε; ring
  have hf := hφ n hn
  rw [he'] at hf
  linarith [mul_le_mul_of_nonneg_right hf hl.le]

end MersennePrimes
