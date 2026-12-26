module

public import MersennePrimes.AuriOrder
public import MersennePrimes.RoughConflict
public import MersennePrimes.AuriProducts
import Mathlib.Tactic

/-! A common prime at four times a rough index still has large order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem four_conflict_order {Z : ℝ} (hz : 15 ≤ Z) {n p : ℕ} (hn : Odd n)
    (hf : freeThrough Z n) (hp : p.Prime) (hd : p ∣ 4*n) (hm : p ∣ mersenne (4*n)) :
    Z < factorOrder p := by
  have hn0 : 0 < n := by obtain ⟨j,hj⟩ := hn; omega
  have hpo := (mersenne_odd.mpr (by positivity : 4*n ≠ 0)).of_dvd_nat hm
  have hpn := (show p.Coprime 4 from hpo.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left hd
  have hzp := hf p hp hpn
  have he : ¬ factorOrder p ∣ 4 := by
    intro he
    have hu := Nat.le_of_dvd (by decide : 0 < mersenne 4) (factorOrder_dvd.mp he)
    rw [show mersenne 4 = 15 by decide] at hu
    exact hzp.not_ge ((Nat.cast_le.mpr hu).trans (by simpa using hz))
  have hi := Nat.mem_divisors.mpr ⟨factorOrder_dvd.mpr hm,(by positivity : 4*n ≠ 0)⟩
  rw [← divisors_coprime_image (by decide : (4:ℕ) ≠ 0) hn0.ne'
    (show Nat.Coprime 4 n from hn.coprime_two_left.pow_left 2)] at hi
  obtain ⟨⟨a,d⟩,ht,h⟩ := mem_image.mp hi
  obtain ⟨ha,hd'⟩ := mem_product.mp ht
  change a*d = factorOrder p at h
  have hd1 : d ≠ 1 := by
    intro hd1
    rw [hd1,mul_one] at h
    exact he (h ▸ Nat.dvd_of_mem_divisors ha)
  have he' := hf _ (Nat.minFac_prime hd1) ((Nat.minFac_dvd d).trans (Nat.dvd_of_mem_divisors hd'))
  rw [← h]
  exact he'.trans_le (Nat.cast_le.mpr ((Nat.minFac_le (Nat.pos_of_mem_divisors hd')).trans
    (Nat.le_mul_of_pos_left d (Nat.pos_of_mem_divisors ha))))

theorem four_shared_cover {η X : ℝ} (hz : 15 ≤ X^η) {n : ℕ} (hn : Odd n)
    (hf : freeThrough (X^η) n) (hu : ((4*n:ℕ):ℝ) ≤ X)
    (h : ¬ (4*n).Coprime (mersenne (4*n))) : 4*n ∈ sharedFactorSet η X := by
  obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hn0 : 0 < 4*n := by obtain ⟨j,hj⟩ := hn; omega
  have hd := factorOrder_gt hn0 hp.one_lt hpm
  have hh := four_conflict_order hz hn hf hp hpn hpm
  have he := factorOrder_dvd_predecessor hp ((mersenne_odd.mpr hn0.ne').of_dvd_nat hpm)
  have hc : p.Coprime (factorOrder p) :=
    Nat.coprime_of_lt_prime (by omega) ((Nat.le_of_dvd (by have := hp.one_lt; omega) he).trans_lt
      (Nat.sub_lt hp.pos Nat.one_pos)) hp
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,
    (Nat.le_of_dvd hn0 hpn).trans (Nat.le_floor hu)⟩,hh⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,Nat.le_floor hu⟩,
      hc.mul_dvd_of_dvd_of_dvd hpn (factorOrder_dvd.mpr hpm)⟩⟩

end MersennePrimes
