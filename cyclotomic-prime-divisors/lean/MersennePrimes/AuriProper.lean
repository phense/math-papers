module

public import MersennePrimes.AuriScale
import Mathlib.Tactic

/-! Every wrong residue of the odd order forces a nontrivial rough quotient. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem five_proper {η X : ℝ} (hx : 8 ≤ X) {q n : ℕ} (h : q ∈ fiveClean η X)
    (hd : n ∣ q/4) (hne : n ≠ q/4) : (n:ℝ)*X^η < X := by
  obtain ⟨_,_,_,_,_,_,_,hn,hu,hf⟩ := five_quarter hx (mem_filter.mp h).1
  obtain ⟨k,hk⟩ := hd
  have hc : k ∣ q/4 := ⟨n,by rw [hk,mul_comm]⟩
  have hk0 := Nat.pos_of_dvd_of_pos hc hn
  have hk1 : k ≠ 1 := fun he ↦ hne (by rw [hk,he,mul_one])
  have hh := hf _ (Nat.minFac_prime hk1) ((Nat.minFac_dvd k).trans hc)
  have hl := hh.trans_le (Nat.cast_le.mpr (Nat.minFac_le (by omega : 0 < k)))
  rw [hk,Nat.cast_mul] at hu
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)) hu

theorem five_proper_cap {η X : ℝ} (hx : 8 ≤ X) {q n : ℕ} (h : q ∈ fiveClean η X)
    (hd : n ∣ q/4) (he : n%8 ≠ 1) : n+2 ≤ fiveCap η X := by
  have hh := (five_quarter hx (mem_filter.mp h).1).2.2.2.2.2.1
  have hx0 : 0 < X := by linarith
  have hi := five_proper hx h hd (fun h ↦ he (by rw [h,hh]))
  exact Nat.add_le_add_right (Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hi.le)) 2

theorem five_mod_three {η X : ℝ} (hx : 8 ≤ X) (hz : 3 ≤ X^η) {q : ℕ}
    (h : q ∈ fiveClean η X) : q ≡ 2 [MOD 3] := by
  obtain ⟨hp,hl,_,_,he,_,_,_,_,hf⟩ := five_quarter hx (mem_filter.mp h).1
  have hq : 3 < q := by exact_mod_cast (show (3:ℝ) < q by linarith)
  have hh : ¬ 3 ∣ q := fun hd ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  have hn : ¬ 3 ∣ q/4 := fun hd ↦ hz.not_gt <| by
    simpa using hf 3 (by decide) hd
  change q%3 = 2%3
  omega

end MersennePrimes
