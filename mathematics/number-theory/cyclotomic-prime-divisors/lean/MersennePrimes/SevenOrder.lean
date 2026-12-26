module

public import MersennePrimes.FactorOrders
public import MersennePrimes.SevenDiscount
import Mathlib.Tactic

/-! A forced divisor at the half predecessor of an odd prime congruent to seven modulo eight. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem seven_order {q : ℕ} (hq : q.Prime) (hr : q ≡ 7 [MOD 8]) :
    q = 2*(q/2)+1 ∧ q/2%4 = 3 ∧ q ∣ mersenne (q/2) ∧
      1 < factorOrder q ∧ factorOrder q ∣ q/2 := by
  change q%8 = 7%8 at hr
  have he : q%8 = 7 := hr
  have : Fact q.Prime := ⟨hq⟩
  have hne : q ≠ 2 := by omega
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inr he)
  have h2 : (2 : ZMod q) ≠ 0 := by
    have hu : ¬ q ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hu
  have ha' : a ≠ 0 := fun h ↦ h2 (by rw [ha,h,zero_mul])
  have hd : q ∣ mersenne (q/2) := by
    rw [divisor_iff_pow,ha,← pow_two,← pow_mul,show 2*(q/2) = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha'
  exact ⟨by omega,by omega,hd,factorOrder_gt (by omega) hq.one_lt hd,factorOrder_dvd.mpr hd⟩

theorem seven_strict {n : ℕ} (hn : 4 ≤ n) : 2*n+1 < mersenne n := by
  suffices 2*n+2 < 2^n by have := succ_mersenne n; omega
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ]
    omega

theorem seven_half {X : ℝ} (hx : 8 ≤ X) {S : Finset ℕ} {q : ℕ}
    (h : q ∈ sevenWindow X S) :
    (X-1)/2 < (q/2:ℕ) ∧ ((q/2:ℕ):ℝ) < X ∧ q/2%4 = 3 ∧ q = 2*(q/2)+1 ∧
    q.Prime ∧ q ∣ mersenne (q/2) ∧ ¬(mersenne (q/2)).Prime ∧
    (∀ l ∈ S, ¬ l ∣ q/2) := by
  obtain ⟨hp,hl,hu,hr,hs⟩ := (mem_sevenWindow (by linarith : 0 ≤ X)).mp h
  obtain ⟨he,h3,hd,_⟩ := seven_order hp hr
  have he' : (q:ℝ) = 2*((q/2:ℕ):ℝ)+1 := by exact_mod_cast he
  have hn : 4 ≤ q/2 := by
    have : 8 < q := by exact_mod_cast (show (8:ℝ) < q by linarith)
    omega
  refine ⟨?_,by linarith,h3,he,hp,hd,?_,?_⟩
  · linarith
  · intro hm
    have heq := (Nat.prime_dvd_prime_iff_eq hp hm).mp hd
    exact (show q < mersenne (q/2) by linarith [seven_strict hn]).ne heq
  · intro l hl hd'
    exact hs l hl (hd'.trans (show q/2 ∣ q-1 from ⟨2,by omega⟩))

theorem seven_real_endpoint :
    23 ∈ sevenWindow (45/2) ∅ ∧ ¬(45:ℝ)/2/2 ≤ (23/2:ℕ) := by
  rw [mem_sevenWindow (by norm_num : (0:ℝ) ≤ 45/2)]
  norm_num [Nat.ModEq]

end MersennePrimes
