module

public import MersennePrimes.JointPrime
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Two-sided transfer from the full ideal sum to the rational prime sum. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Real Finset

theorem jointGroup_cost (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n r : ℕ)
    {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F) (hx : 2 ≤ x) {q : ℕ} (hq : q.Prime)
    (hu : (q:ℝ) ≤ 3*x) :
    |jointGroup K f x q - (Module.finrank ℚ K:ℝ)*jointWeight n r f x q| ≤
      (Module.finrank ℚ K:ℝ)*(log (3*x)*F) := by
  obtain ⟨hl,hh⟩ := jointGroup_bound K hf hx hq
  obtain ⟨hw,hb⟩ := jointWeight_bound n r hf hq hu
  have hn : 0 ≤ (Module.finrank ℚ K:ℝ) := by positivity
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mul_nonneg hn hw)).trans hh,
    (sub_le_self _ hl).trans (mul_le_mul_of_nonneg_left hb hn)⟩

theorem jointPrime_error {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n r : ℕ}
    (hn : 2 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F) (hx : 2 ≤ x) (hns : (n:ℝ) ≤ √(3*x)) :
    |(∑' v : HeightOneSpectrum (𝓞 K), jointProfile f x (Ideal.absNorm v.asIdeal)) -
        (Module.finrank ℚ K:ℝ)*jointPrimeTheta n r f x| ≤
      √(3*x) * ((Module.finrank ℚ K:ℝ)*(log (3*x)*F)) := by
  let S := Nat.primesLE ⌊3*x⌋₊
  let T := S.filter fun q : ℕ ↦ (q:ℝ) ≤ √(3*x)
  let N := (Module.finrank ℚ K:ℝ)
  let g (q : ℕ) := jointGroup K f x q - N*jointWeight n r f x q
  have hs : T ⊆ Icc 1 ⌊√(3*x)⌋₊ := by
    intro q hq
    obtain ⟨hp,hu⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,Nat.le_floor hu⟩
  have ht : (T.card:ℝ) ≤ √(3*x) := by
    have hc := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have he : ∑ q ∈ S, g q = ∑ q ∈ T, g q := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro q hq h
    have hu : √(3*x) < (q:ℝ) := lt_of_not_ge fun h' ↦ h (mem_filter.mpr ⟨hq,h'⟩)
    have hnq : n < q := by exact_mod_cast hns.trans_lt hu
    have hv : 3*x < (q:ℝ)^2 := Real.lt_sq_of_sqrt_lt hu
    exact sub_eq_zero.mpr (jointGroup_large hn hr hd hk (Nat.prime_of_mem_primesLE hq)
      hnq hf.2.1 hx hv)
  rw [jointGroup_sum K hf.2.1 hx,jointPrimeTheta,mul_sum,← sum_sub_distrib]
  change |∑ q ∈ S, g q| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ T, N*(log (3*x)*F) := by
      refine sum_le_sum fun q hq ↦ ?_
      obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
      exact jointGroup_cost K n r hf hx hp
        ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (log_nonneg (by linarith)) hf.1))

end MersennePrimes
