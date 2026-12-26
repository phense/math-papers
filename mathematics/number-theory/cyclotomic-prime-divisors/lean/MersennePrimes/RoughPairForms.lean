module

public import MersennePrimes.PairTranslate
import Mathlib.Tactic

/-! Switch the sifted variable to a rough complement, which need not be prime. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def freeThrough (Z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → Z < p

theorem freeThrough_of_dvd {Z : ℝ} {a b : ℕ} (h : freeThrough Z b) (hd : a ∣ b) :
    freeThrough Z a := fun p hp ha ↦ h p hp (ha.trans hd)

theorem freeThrough_mono {Y Z : ℝ} (hy : Y ≤ Z) {n : ℕ} (h : freeThrough Z n) :
    freeThrough Y n := fun p hp ha ↦ hy.trans_lt (h p hp ha)

theorem pair_sifting_eq {d z : ℕ} (hd : freeThrough z d) :
    Nat.twoStepSiftingProd (2*d) 1 z = Nat.twoStepSiftingProd 1 1 z := by
  unfold Nat.twoStepSiftingProd
  apply prod_congr _ (fun _ _ ↦ rfl)
  ext p
  simp only [mem_filter]
  refine and_congr_right fun h ↦ and_congr_right fun hp ↦ ?_
  have hnd : ¬ p ∣ d := fun h' ↦ (hd p hp h').not_ge (by exact_mod_cast (mem_Icc.mp h).2)
  simp [hp.dvd_mul,hnd]

theorem pair_selberg_eq {d z : ℕ} (hd : freeThrough z d) (Y y : ℝ) :
    (BoundingSieve.twoStep (2*d) 1 Y z).selbergSum z =
      (BoundingSieve.twoStep 1 1 y z).selbergSum z := by
  simp only [BoundingSieve.selbergSum_def,BoundingSieve.twoStep_prodPrimes,pair_sifting_eq hd]
  refine sum_congr rfl fun l hl ↦ ?_
  have hh := (Nat.mem_divisors.mp (mem_filter.mp hl).1).1
  rw [BoundingSieve.twoStep_selbergTerms_eq _ _ _ _ ((pair_sifting_eq hd).symm ▸ hh :
    l ∣ Nat.twoStepSiftingProd (2*d) 1 z),BoundingSieve.twoStep_selbergTerms_eq _ _ _ _ hh]

@[expose] def roughPairForms (d z : ℕ) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter (fun k : ℕ ↦
    (k*(2*d*k+1)).Coprime (Nat.twoStepSiftingProd (2*d) 1 z))

theorem roughPairForms_count (d z : ℕ) (Y : ℝ) :
    (roughPairForms d z Y).card =
      Int.linearFormsSiftedCount 2 (Fin.cons 1 fun _ ↦ ((2*d:ℕ):ℤ)) (Fin.cons 0 fun _ ↦ 1)
        Y (Nat.twoStepSiftingProd (2*d) 1 z) := by
  unfold roughPairForms Int.linearFormsSiftedCount
  apply congrArg Finset.card
  ext k
  simp [Nat.coprime_iff_gcd_eq_one,Fin.prod_univ_two]
  have he : ((k*(2*d*k+1):ℕ):ℤ) = (k:ℤ)*(2*d*k+1) := by push_cast; rfl
  rw [← he,Int.natAbs_natCast]
  simp

theorem roughPairForms_upper {d z : ℕ} (hz : 1 ≤ z) {Y : ℝ} (hy : 0 ≤ Y) :
    ((roughPairForms d z Y).card:ℝ) ≤
      Y/(BoundingSieve.twoStep (2*d) 1 Y z).selbergSum z +
        (z:ℝ)^2*(1+log (2*(z:ℝ)))^3 := by
  rw [roughPairForms_count]
  have h := Int.linearFormsSiftedCount_le_div_selbergSum_add 2
    (Fin.cons 1 fun _ ↦ ((2*d:ℕ):ℤ)) (Fin.cons 0 fun _ ↦ 1) Y _
    (Nat.squarefree_twoStepSiftingProd (2*d) 1 z)
    (fun _ hp h ↦ Int.linearFormSolutionCount_two_pos_of_dvd hp h)
    (fun _ hp h ↦ Int.linearFormSolutionCount_two_lt_of_dvd hp h) hz
  rw [max_eq_left hy] at h
  exact h.trans (add_le_add le_rfl (Int.sum_divisors_twoStepSiftingProd_lcm_le (2*d) 1 hz))

end MersennePrimes
