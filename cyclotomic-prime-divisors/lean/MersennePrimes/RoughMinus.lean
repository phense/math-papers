module

public import MersennePrimes.RoughCyclotomic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-! A binary congruence for every squarefree index with no small prime divisor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Polynomial

theorem cyclotomic_mod (n m : ℕ) :
    (Nat.cyclotomicEval n 2 : ZMod m) = (cyclotomic n (ZMod m)).eval 2 := by
  have he := congrArg (Int.castRingHom (ZMod m)) (Nat.intCast_cyclotomicEval
    (n := n) (by decide : 1 ≤ (2:ℕ)))
  rw [← cyclotomic.eval_apply] at he
  simpa only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat] using he

theorem cyclotomic_prime_step {b n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : ¬ p ∣ n) (hb : b ≤ p) :
    (Nat.cyclotomicEval (n*p) 2 : ZMod (2^b)) * Nat.cyclotomicEval n 2 = 1 := by
  have h0 : (2 : ZMod (2^b))^p = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^p) (2^b)).mpr (pow_dvd_pow 2 hb)
  rw [cyclotomic_mod,cyclotomic_mod,← eval_mul,← cyclotomic_expand_eq_cyclotomic_mul hp hd,
    expand_eval,h0,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ hn]

theorem cyclotomic_rough_minus {b n : ℕ} (hn : 1 < n) (hs : Squarefree n)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → b ≤ p) :
    (Nat.cyclotomicEval n 2 : ZMod (2^b)) = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n.Prime
    · have h0 : (2 : ZMod (2^b))^n = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff (2^n) (2^b)).mpr
          (pow_dvd_pow 2 (hr n h dvd_rfl))
      have he := congrArg (fun m : ℕ ↦ (m : ZMod (2^b))) (succ_mersenne n)
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,h0] at he
      rw [cyclotomic_mersenne_prime h]
      exact eq_neg_of_add_eq_zero_left he
    have hp := Nat.minFac_prime hn.ne'
    obtain ⟨m,hm⟩ := Nat.minFac_dvd n
    have hmn : m ∣ n := ⟨n.minFac,by rw [← mul_comm,← hm]⟩
    have hm0 := Nat.pos_of_dvd_of_pos hmn (by omega : 0 < n)
    have hm1 : 1 < m := by
      by_contra! hle
      have h' : n = n.minFac := by simpa only [show m = 1 by omega,mul_one] using hm
      exact h (h'.symm ▸ hp)
    have hm' : m < n := (one_mul m).symm.trans_lt
      ((Nat.mul_lt_mul_of_pos_right hp.one_lt hm0).trans_eq hm.symm)
    have hi := ih m hm' hm1 (hs.squarefree_of_dvd hmn) (fun p h₁ h₂ ↦ hr p h₁ (h₂.trans hmn))
    have hnd := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul (hm ▸ hs :
      Squarefree (n.minFac*m)))
    have hh := cyclotomic_prime_step hm1 hp hnd (hr _ hp (Nat.minFac_dvd n))
    rw [mul_comm m,← hm,hi,mul_neg_one] at hh
    exact neg_eq_iff_eq_neg.mp hh

end MersennePrimes
