module

public import MersennePrimes.AuriIndices
import Mathlib.Tactic

/-! Both coprime factors exceed a polynomial allowance times a smaller exponential. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem rough_four_large {η β θ : ℝ} (hη : 0 < η) (hβ : 0 < β) (ht : θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ roughParts η X, Odd n → X^β ≤ n →
      2*X*(2:ℝ)^(θ*n)*2^(n+2) < Nat.cyclotomicEval (4*n) 2 := by
  let ε := (1-θ)/4
  have he : 0 < ε := by unfold ε; linarith
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hh := (isLittleO_log_rpow_atTop hβ).bound (by positivity : 0 < ε*log 2)
  filter_upwards [hh,roughParts_totient hη he,eventually_ge_atTop (32:ℝ)]
    with X h hφ hx n hn ho hb
  have hx0 : 0 < X := by linarith
  have hp := ((mem_roughParts hx0.le).mp hn).1
  have hx1 := log_pos (show 1 < X by linarith)
  rw [Real.norm_of_nonneg hx1.le,Real.norm_of_nonneg (by positivity)] at h
  have hi : log (32*X) ≤ 2*ε*log 2*n := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num) hx,mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ ε*log 2)]
  refine lt_of_le_of_lt ?_ (Nat.two_pow_totient_div_four_lt_cyclotomicEval
    (by positivity : 0 < 4*n) (by decide : 1 < (2:ℕ)))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),
    show 2*X*(2:ℝ)^(θ*n)*2^(n+2)*4 = (32*X)*2^(θ*n)*2^n by rw [pow_add]; ring,
    ← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow (by norm_num : (0:ℝ)<2),
    log_pow,log_pow,four_odd_totient ho]
  push_cast
  have he' : (n:ℝ)*(1-ε) = (2*ε*n+θ*n+n)/2 := by unfold ε; ring
  have hf := hφ n hn
  rw [he'] at hf
  linarith [mul_le_mul_of_nonneg_right hf hl.le]

theorem rough_auri_large {η β θ : ℝ} (hη : 0 < η) (hβ : 0 < β) (ht : θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ roughParts η X, Odd n → X^β ≤ n →
      ∀ σ : ℤ, σ^2 = 1 → 2*X*(2:ℝ)^(θ*n) < auriPart σ n := by
  filter_upwards [rough_four_large hη hβ ht] with X he n hn ho hb σ hs
  have hh := he n hn ho hb
  rw [← auriPart_mul hs ho,Nat.cast_mul] at hh
  have hu : (auriPart (-σ) n:ℝ) ≤ (2:ℝ)^(n+2) := by
    exact_mod_cast auriPart_le (by simpa using hs : (-σ)^2 = 1) ho
  exact lt_of_mul_lt_mul_right (hh.trans_le (mul_le_mul_of_nonneg_left hu
    (Nat.cast_nonneg _))) (by positivity)

end MersennePrimes
