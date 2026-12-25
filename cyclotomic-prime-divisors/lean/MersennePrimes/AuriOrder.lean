module

public import MersennePrimes.AuriSupply
public import MersennePrimes.PrimitiveOnly
import Mathlib.Tactic

/-! A prime congruent to five modulo eight first divides at four times an odd index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def oddQuarterOrder (q : ℕ) := factorOrder q / 4

theorem five_not_half {q : ℕ} (hp : q.Prime) (h : q ≡ 5 [MOD 8]) :
    ¬ factorOrder q ∣ q/2 := by
  change q%8 = 5%8 at h
  have : Fact q.Prime := ⟨hp⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    have hu : ¬ q ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hu
  intro hd
  have hs := (ZMod.euler_criterion q h2).mpr (orderOf_dvd_iff_pow_eq_one.mp hd)
  have he := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp hs
  omega

theorem five_exact_order {q : ℕ} (hp : q.Prime) (h : q ≡ 5 [MOD 8]) :
    factorOrder q = 4*oddQuarterOrder q ∧ oddQuarterOrder q ∣ q/4 ∧
      Odd (oddQuarterOrder q) ∧ 0 < oddQuarterOrder q ∧
      Nat.IsZsigmondyPrime 2 (4*oddQuarterOrder q) q := by
  have hno := five_not_half hp h
  change q%8 = 5%8 at h
  have hd := factorOrder_dvd_predecessor hp (Nat.odd_iff.mpr (by omega))
  obtain ⟨k,hk⟩ := hd
  have ho : Odd k := by
    rcases Nat.even_or_odd k with ⟨r,hr⟩|he
    · rw [hr,mul_add] at hk
      exact False.elim (hno ⟨r,by omega⟩)
    exact he
  have h4 : 4 ∣ factorOrder q := (show Nat.Coprime 4 k from ho.coprime_two_left.pow_left 2
    ).dvd_of_dvd_mul_right (by rw [← hk]; omega)
  have he : factorOrder q = 4*oddQuarterOrder q := (Nat.mul_div_cancel' h4).symm
  have hv : oddQuarterOrder q ∣ q/4 := by
    rw [he,mul_assoc] at hk
    exact ⟨k,by omega⟩
  have hl := Nat.pos_of_dvd_of_pos hv (by omega : 0 < q/4)
  refine ⟨he,hv,(Nat.odd_iff.mpr (by omega : q/4%2 = 1)).of_dvd_nat hv,hl,?_⟩
  apply (Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2:ℕ))
    (by positivity) hp).mpr
  simpa only [Nat.cast_ofNat,factorOrder] using he

theorem five_large_order {q : ℕ} (hp : q.Prime) (h : q ≡ 5 [MOD 8]) (hl : 15 < q) :
    1 < oddQuarterOrder q := by
  obtain ⟨_,_,_,hn,hz⟩ := five_exact_order hp h
  by_contra! hle
  have hd := hz.dvd
  rw [show oddQuarterOrder q = 1 by omega] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2^(4*1)-1) hd
  omega

end MersennePrimes
