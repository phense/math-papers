module

public import MersennePrimes.AuriBinary
import Mathlib.Tactic

/-! The other signed part is always five modulo eight at rough squarefree indices. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auriPart_init : auriPart 1 1 = 5 := (auriPart_one 1 (by decide)).trans (by decide)

theorem auriPart_five {b p : ℕ} (hp : p.Prime) (ho : Odd p) (hb : 2*b ≤ p) :
    (auriPart 1 p : ZMod (2^b))*5 = 1 := by
  have he := auriPart_inverse (by decide : (1:ℤ)^2 = 1) hp ho (by decide : Odd (1:ℕ))
    (Nat.coprime_one_right _) hb
  simpa only [mul_one,auriPart_init,Nat.cast_ofNat] using he

theorem auriPart_eight {n : ℕ} (hn : Odd n) (hs : Squarefree n) (hr : auriRough 3 n) :
    (auriPart 1 n : ZMod 8) = 5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · rw [h,auriPart_init,Nat.cast_ofNat]
    have hn0 : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
    have hp := Nat.minFac_prime h
    obtain ⟨m,hm⟩ := Nat.minFac_dvd n
    have hd : m ∣ n := ⟨n.minFac,by rw [mul_comm,← hm]⟩
    have hmo := hn.of_dvd_nat hd
    have hm0 := Nat.pos_of_dvd_of_pos hd hn0
    have hlt : m < n := (one_mul m).symm.trans_lt
      ((Nat.mul_lt_mul_of_pos_right hp.one_lt hm0).trans_eq hm.symm)
    have hc : n.minFac.Coprime m := Nat.coprime_of_squarefree_mul (hm ▸ hs)
    have he : (auriPart 1 (n.minFac*m) : ZMod 8)*auriPart 1 m = 1 :=
      auriPart_inverse (by decide : (1:ℤ)^2 = 1) hp (hn.of_dvd_nat (Nat.minFac_dvd n))
        hmo hc (hr _ hp (Nat.minFac_dvd n))
    rw [← hm,ih m hlt hmo (hs.squarefree_of_dvd hd) (auriRough_dvd hr hd)] at he
    exact (by decide : ∀ a : ZMod 8, a*5 = 1 → a = 5) _ he

end MersennePrimes
