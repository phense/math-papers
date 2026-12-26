module

public import MersennePrimes.WeightedUpper
public import MersennePrimes.ChoiceDimension
import Mathlib.Tactic

/-! Direct fundamental lemma for weights on the shifted label. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem weightedSift_label (A P : Finset ℕ) (w : ℕ → ℝ) (hp : ∀ p ∈ P, p.Prime) :
    A.siftedSum w (fun q ↦ (q-1).gcd (∏ p ∈ P, p)) = weightedSift A P w := by
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext q
  rw [mem_filter,mem_filter,← Nat.coprime_iff_gcd_eq_one,Nat.coprime_prod_right_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ forall_congr' fun h ↦ ?_
  exact Nat.coprime_comm.trans (hp p h).coprime_iff_not_dvd

theorem weightedHits_cost {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (A : Finset ℕ) (w g : ℕ → ℝ) (X Z : ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d : ℕ ↦ (d:ℝ) ≤ Z),
      |weightedHits A w d - choiceExtension g d * X|) ≤
    ∑ D ∈ choiceLevel P Z, |weightedHits A w (∏ p ∈ D, p) - X*∏ p ∈ D, g p| := by
  let M := ∏ p ∈ P, p
  have he : M.primeFactors = P := Nat.primeFactors_prod hp
  have hm : Squarefree M := by simpa only [he] using Nat.squarefree_prod_primeFactors M
  have hd (d : ℕ) (h : d ∈ M.divisors.filter (fun d : ℕ ↦ (d:ℝ) ≤ Z)) :
      (∏ p ∈ d.primeFactors, p) = d ∧ d.primeFactors ⊆ P ∧ (d:ℝ) ≤ Z := by
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨hd,hM⟩ := Nat.mem_divisors.mp h
    refine ⟨Nat.prod_primeFactors_of_squarefree (hm.squarefree_of_dvd hd),?_,h'⟩
    rw [← he]
    exact Nat.primeFactors_mono hd hM
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro a ha b hb heq
    exact (hd a ha).1.symm.trans ((congrArg (fun T : Finset ℕ ↦ ∏ p ∈ T, p) heq).trans (hd b hb).1)
  · intro D hD
    obtain ⟨d,h,rfl⟩ := mem_image.mp hD
    obtain ⟨hs,ht,hu⟩ := hd d h
    exact mem_filter.mpr ⟨mem_powerset.mpr ht,by rwa [hs]⟩
  · intro d h
    rw [(hd d h).1,choiceExtension,mul_comm _ X]
  · exact fun _ _ _ ↦ abs_nonneg _

theorem weightedUpper_pinned : WeightedUpper := by
  intro L
  let D := max 1 L
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨C,hC,h⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι := ℕ)
    (show 0 < 3*D/log 2 by positivity)
    (show 1 ≤ exp (6*D) from Real.one_le_exp_iff.mpr (by positivity))
  let u := ((10:ℕ):ℝ)
  let Y := C*u^(-u/2)
  have hy : 0 < Y := by unfold Y u; positivity
  refine ⟨1+Y,by positivity,?_⟩
  intro A w hw z hz P hp X g hX hg hc
  let M := ∏ p ∈ P, p
  have hp' : ∀ p ∈ P, Nat.Prime p := fun p h ↦ (hp p h).1
  have he : M.primeFactors = P := Nat.primeFactors_prod hp'
  have hm : Squarefree M := by simpa only [he] using Nat.squarefree_prod_primeFactors M
  have hd' := choiceExtension_dimension hd hp' hg
    (fun v hv ↦ (hc v hv).trans (le_max_right _ _))
  have hs := h A M hm w (fun q ↦ q-1) (choiceExtension g) hw X z
    hX hz hd' (by rw [he]; exact fun p h ↦ (hp p h).2) u (by norm_num [u])
  have ht : (∏ p ∈ P, (1-choiceExtension g p)) = ∏ p ∈ P, (1-g p) := by
    refine prod_congr rfl fun p h ↦ ?_
    rw [choiceExtension_prime _ (hp' p h)]
  have hu : z^u = z^10 := Real.rpow_natCast z 10
  rw [weightedSift_label _ _ _ hp',he,ht,hu] at hs
  have hr := le_trans (le_abs_self _) (hs.trans
    (add_le_add le_rfl (weightedHits_cost hp' A w g X (z^10))))
  have hb : 0 ≤ ∑ T ∈ choiceLevel P (z^10),
      |weightedHits A w (∏ p ∈ T, p) - X*∏ p ∈ T, g p| := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Y at hy ⊢
  linarith only [hr,mul_nonneg hy.le hb]

end MersennePrimes
