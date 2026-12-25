module

public import MersennePrimes.AuriTransition
import Mathlib.Tactic

/-! Each signed factor is a divisibility sequence on the odd indices. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auri_multiple {σ : ℤ} (hs : σ^2 = 1) {m : ℕ} (hm : Odd m) (j : ℕ) :
    auri σ m ∣ auri σ (m*(2*j+1)) := by
  let R := ZMod (auri σ m)
  have he : (m*(2*j+1)+1)/2 = m*j+(m+1)/2 := by
    rw [show m*(2*j+1) = 2*(m*j)+m by ring]
    omega
  have hn := hm.mul (show Odd (2*j+1) from ⟨j,rfl⟩)
  have hu := (ZMod.natCast_eq_zero_iff (auri σ m) (auri σ m)).mpr dvd_rfl
  rw [auri_mod hs hm] at hu
  rw [← ZMod.natCast_eq_zero_iff,auri_mod hs hn,Nat.cast_mul,map_mul,Int.cast_mul,
    he,pow_add,pow_mul 2 m j,pow_mul 2 m (2*j+1),auri_twist (auri_root hs hm)]
  linear_combination ((ZMod.χ₈ ((2*j+1:ℕ):ZMod 8):ℤ) : R)*((2:R)^m)^j*hu

theorem auri_divisibility {σ : ℤ} (hs : σ^2 = 1) {m n : ℕ} (hn : Odd n) (hd : m ∣ n) :
    auri σ m ∣ auri σ n := by
  have hm := hn.of_dvd_nat hd
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := hn.of_dvd_nat (dvd_mul_left k m)
  exact auri_multiple hs hm j

end MersennePrimes
