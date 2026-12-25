module

public import MersennePrimes.PrimitiveLayers
import Mathlib.Tactic

/-! Counting all prime moduli with positive order up to a given real number. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def lowOrderUnion (N : ℕ) :=
  (Icc 1 N).biUnion fun n ↦ (mersenne n).primeFactors

theorem mem_lowOrderUnion {N q : ℕ} (hq : q.Prime)
    (hp : 0 < orderOf (2 : ZMod q)) (hu : orderOf (2 : ZMod q) ≤ N) :
    q ∈ lowOrderUnion N := by
  let n := orderOf (2 : ZMod q)
  have he := congrArg (fun m : ℕ ↦ (m:ZMod q)) (succ_mersenne n)
  have hh : (2 : ZMod q)^n = 1 := orderOf_dvd_iff_pow_eq_one.mp dvd_rfl
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hh,add_eq_right] at he
  exact mem_biUnion.mpr ⟨n,mem_Icc.mpr ⟨hp,hu⟩,Nat.mem_primeFactors.mpr
    ⟨hq,(ZMod.natCast_eq_zero_iff _ _).mp he,(mersenne_pos.mpr hp).ne'⟩⟩

theorem mersenne_distinct_bound {n : ℕ} (hn : 0 < n) :
    (mersenne n).primeFactors.card < n := by
  apply (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
  calc
    _ = ∏ _q ∈ (mersenne n).primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ q ∈ (mersenne n).primeFactors, q :=
      prod_le_prod fun _ hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ mersenne n := Nat.le_of_dvd (mersenne_pos.mpr hn) (Nat.prod_primeFactors_dvd _)
    _ < 2^n := by have := succ_mersenne n; omega

theorem lowOrderUnion_card (N : ℕ) : (lowOrderUnion N).card ≤ N^2 := by
  unfold lowOrderUnion
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ N ?_).trans ?_)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact (mersenne_distinct_bound hl).le.trans hu
  rw [smul_eq_mul,sq,Nat.card_Icc,Nat.add_sub_cancel]

theorem lowOrderUnion_real {Y : ℝ} (hy : 0 ≤ Y) :
    ((lowOrderUnion ⌊Y⌋₊).card:ℝ) ≤ Y^2 := by
  have he := (Nat.cast_le (α := ℝ)).mpr (lowOrderUnion_card ⌊Y⌋₊)
  rw [Nat.cast_pow] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le hy) _)

end MersennePrimes
