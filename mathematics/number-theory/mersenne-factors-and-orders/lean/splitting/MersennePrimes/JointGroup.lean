module

public import MersennePrimes.JointRows
public import MersennePrimes.JointBound
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! A finite sum over rational primes for the full smoothed ideal series. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Real Finset

@[expose] def jointGroup (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (f : ℝ → ℝ) (x : ℝ) (q : ℕ) :=
  ∑ v ∈ jointRows K q, jointProfile f x (Ideal.absNorm v.asIdeal)

theorem jointGroup_sum (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3) {x : ℝ} (hx : 2 ≤ x) :
    (∑' v : HeightOneSpectrum (𝓞 K), jointProfile f x (Ideal.absNorm v.asIdeal)) =
      ∑ q ∈ Nat.primesLE ⌊3*x⌋₊, jointGroup K f x q := by
  classical
  let S := Nat.primesLE ⌊3*x⌋₊
  have hd : (S : Set ℕ).PairwiseDisjoint (jointRows K) := by
    intro q _ r _ hn
    exact disjoint_left.mpr fun v h k ↦ hn ((mem_jointRows.mp h).symm.trans (mem_jointRows.mp k))
  rw [tsum_eq_sum (s := S.biUnion (jointRows K)) ?_,sum_biUnion hd]
  · rfl
  intro v hv
  have hp := jointBelow_prime v
  have hu := (jointBelow_norm v).1
  apply jointProfile_zero hf hx (hp.one_lt.trans_le hu)
  by_contra! h
  exact hv (mem_biUnion.mpr ⟨jointBelow v,Nat.mem_primesLE.mpr
    ⟨hu.trans (Nat.le_floor h),hp⟩,mem_jointRows.mpr rfl⟩)

theorem jointGroup_bound (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F) (hx : 2 ≤ x) {q : ℕ} (hq : q.Prime) :
    0 ≤ jointGroup K f x q ∧
      jointGroup K f x q ≤ (Module.finrank ℚ K:ℝ) * (log (3*x)*F) := by
  have hb (v : HeightOneSpectrum (𝓞 K)) :=
    jointProfile_bound hf hx ((jointBelow_prime v).one_lt.trans_le (jointBelow_norm v).1)
  refine ⟨sum_nonneg fun v _ ↦ (hb v).1,?_⟩
  have hl := log_nonneg (by linarith : 1 ≤ 3*x)
  calc
    _ ≤ ∑ _v ∈ jointRows K q, log (3*x)*F := sum_le_sum fun v _ ↦ (hb v).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (jointRows_size K hq).2)
        (mul_nonneg hl hf.1)

end MersennePrimes
