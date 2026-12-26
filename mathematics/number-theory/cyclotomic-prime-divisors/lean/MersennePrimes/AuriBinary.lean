module

public import MersennePrimes.AuriInvert
import Mathlib.Tactic

/-! Dyadic residues of the signed factors and their products. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def auriRough (b n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → 2*b ≤ p

theorem auriRough_dvd {b m n : ℕ} (h : auriRough b n) (hd : m ∣ n) :
    auriRough b m := fun p hp h' ↦ h p hp (h'.trans hd)

theorem auri_binary {σ : ℤ} (hs : σ^2 = 1) {n b : ℕ} (hn : Odd n) (hb : 2*b ≤ n) :
    (auri σ n : ZMod (2^b)) = 1 := by
  have he (k : ℕ) (hk : b ≤ k) : (2:ZMod (2^b))^k = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^k) (2^b)).mpr (pow_dvd_pow 2 hk)
  rw [auri_mod hs hn,he n (by omega),he _ (by omega),zero_add,mul_zero,add_zero]

theorem auriPart_one (σ : ℤ) (hs : σ^2 = 1) : auriPart σ 1 = auri σ 1 := by
  simpa using auriPart_prod hs (by decide : Odd (1:ℕ))

theorem auriPart_negative {n b : ℕ} (hn : Odd n) (hr : auriRough b n) :
    (auriPart (-1) n : ZMod (2^b)) = 1 := by
  have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  refine divisor_products_one (fun d ↦ (auriPart (-1) d : ZMod (2^b))) hn0 ?_
  intro t ht
  rw [← Nat.cast_prod,auriPart_prod (by decide : (-1:ℤ)^2 = 1) (hn.of_dvd_nat ht)]
  by_cases he : t = 1
  · rw [he,show auri (-1) 1 = 1 by decide,Nat.cast_one]
  have ht0 := Nat.pos_of_dvd_of_pos ht (Nat.pos_of_ne_zero hn0)
  exact auri_binary (by decide) (hn.of_dvd_nat ht)
    ((hr _ (Nat.minFac_prime he) ((Nat.minFac_dvd t).trans ht)).trans
      (Nat.minFac_le ht0))

theorem auriPart_inverse {σ : ℤ} (hs : σ^2 = 1) {b p m : ℕ}
    (hp : p.Prime) (ho : Odd p) (hm : Odd m) (hc : p.Coprime m) (hb : 2*b ≤ p) :
    (auriPart σ (p*m) : ZMod (2^b)) * auriPart σ m = 1 := by
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  refine divisor_products_one (fun t ↦
    (auriPart σ (p*t) : ZMod (2^b)) * auriPart σ t) hm0 ?_
  intro t ht
  have ht0 := Nat.pos_of_dvd_of_pos ht (Nat.pos_of_ne_zero hm0)
  have ht' := hm.of_dvd_nat ht
  rw [prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,auriPart_prod hs ht',
    ← Nat.cast_mul,auriPart_prime_prod hs hp ho ht' (hc.of_dvd_right ht)]
  exact auri_binary hs (ho.mul ht') (hb.trans (Nat.le_mul_of_pos_right _ ht0))

end MersennePrimes
