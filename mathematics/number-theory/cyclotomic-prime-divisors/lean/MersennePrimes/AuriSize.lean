module

public import MersennePrimes.AuriLift
import Mathlib.Tactic

/-! Both signed parts are nontrivial when the cyclotomic degree is large. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auriPart_le {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    auriPart σ n ≤ 2^(n+2) :=
  (Nat.le_of_dvd (auri_pos hs hn) (Nat.gcd_dvd_right _ _)).trans (auri_le hs hn)

theorem auriPart_gt {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n)
    (ht : n+4 ≤ (4*n).totient) : 1 < auriPart σ n := by
  have hn0 : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
  have hu : (2:ℝ)^(n+2) < Nat.cyclotomicEval (4*n) 2 := by
    refine lt_of_le_of_lt ?_ (Nat.two_pow_totient_div_four_lt_cyclotomicEval
      (by positivity : 0 < 4*n) (by decide : 1 < (2:ℕ)))
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ht
  have hh : 2^(n+2) < Nat.cyclotomicEval (4*n) 2 := by exact_mod_cast hu
  by_contra! h
  have hb := auriPart_le (by simpa using hs : (-σ)^2 = 1) hn
  rw [← auriPart_mul hs hn] at hh
  exact hh.not_ge ((Nat.mul_le_mul_right _ h).trans (by rw [one_mul]; exact hb))

theorem auriPart_power_size {σ : ℤ} (hs : σ^2 = 1) {n q j : ℕ}
    (hn : Odd n) (hq : q.Prime) (he : auriPart σ n = q^j) : j ≤ n+2 := by
  have hh := auriPart_le hs hn
  rw [he] at hh
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_le_pow_left hq.two_le j).trans hh)

theorem auriPart_negative_exclusion {n q b j : ℕ} (hn : Odd n)
    (hr : auriRough b n) (hb : 8*(n+2) < 2^b)
    (hq : q.Prime) (h : q ≡ 5 [MOD 8]) (hj : 0 < j) : auriPart (-1) n ≠ q^j := by
  intro he
  have hh := auriPart_negative hn hr
  rw [he,Nat.cast_pow] at hh
  exact hb.not_ge ((five_power_lower h hj hh).trans (Nat.mul_le_mul_left _
    (auriPart_power_size (by decide : (-1:ℤ)^2 = 1) hn hq he)))

end MersennePrimes
