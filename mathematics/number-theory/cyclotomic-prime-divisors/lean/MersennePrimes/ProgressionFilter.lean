module

public import MersennePrimes.ProgressionPredecessor
import Mathlib.Tactic

/-! Uniform sieve for a reduced residue class with a coprime set of predecessor tests. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction

@[expose] def progressionSift (a M : ℕ) (X : ℝ) (S : Finset ℕ) :=
  (predecessorPrimes a M X).filter fun q ↦ ∀ l ∈ S, ¬ l ∣ q-1

theorem progression_sifted (a M : ℕ) (X : ℝ) {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) :
    (predecessorPrimes a M X).siftedSum (fun _ ↦ 1)
      (fun q ↦ (q-1).gcd (∏ l ∈ S, l)) = ((progressionSift a M X S).card:ℝ) := by
  rw [siftedSum,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext q
  rw [progressionSift,mem_filter,mem_filter,← Nat.coprime_iff_gcd_eq_one,Nat.coprime_prod_right_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun l ↦ forall_congr' fun hl ↦
    Nat.coprime_comm.trans (hs l hl).coprime_iff_not_dvd

theorem progression_error {a M P : ℕ} (ha : a.Coprime M) (hm : 0 < M) (hc : M.Coprime P)
    {X Y : ℝ} (hx : 2 ≤ X) (hy : M*Y ≤ X^(1/4:ℝ)) :
    (∑ d ∈ P.divisors with ((d:ℕ):ℝ) ≤ Y,
      |(∑ q ∈ predecessorPrimes a M X with d ∣ q-1, (1:ℝ)) -
      residueWeight d * (TauCeti.Real.logIntegral X/M.totient)|) ≤
        ∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d := by
  let T := P.divisors.filter fun d ↦ ((d:ℕ):ℝ) ≤ Y
  have he : T.image (fun d ↦ M*d) ⊆ Icc 1 ⌊X^(1/4:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    refine mem_Icc.mpr ⟨Nat.mul_pos hm (Nat.pos_of_mem_divisors h₁),Nat.le_floor ?_⟩
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans hy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun d _ _ ↦ maxPiModError_nonneg X d))
  rw [sum_image (by intro u _ v _ huv; exact Nat.eq_of_mul_eq_mul_left hm huv)]
  refine sum_le_sum fun d hd ↦ progression_predecessor_error ha hm
    (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    (hc.of_dvd_right (Nat.mem_divisors.mp (mem_filter.mp hd).1).1) hx

theorem progression_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ {a M : ℕ}, a.Coprime M → 0 < M → ∀ {X Y u : ℝ},
      2 ≤ X → 2 ≤ Y → 1 ≤ u → M*Y^u ≤ X^(1/4:ℝ) →
      ∀ {S : Finset ℕ}, (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ Y ∧ M.Coprime l) →
      |((progressionSift a M X S).card:ℝ) -
        TauCeti.Real.logIntegral X/M.totient * ∏ l ∈ S, (1-residueWeight l)| ≤
        C * u^(-u/2) * (TauCeti.Real.logIntegral X/M.totient) * (∏ l ∈ S, (1-residueWeight l)) +
          ∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d := by
  have ht := residue_dimension (P := 1) (by simp)
  obtain ⟨C,hC,h⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι := ℕ) ht.1 ht.2.1
  refine ⟨C,hC,fun {a M} ha hm {X Y u} hx hy hu hy' {S} hs ↦ ?_⟩
  let P := ∏ l ∈ S, l
  have he : P.primeFactors = S := Nat.primeFactors_prod fun l hl ↦ (hs l hl).1
  have hsq : Squarefree P := by simpa only [he] using Nat.squarefree_prod_primeFactors P
  have hg := residue_dimension (P := P) (by rw [he]; exact fun l hl ↦ (hs l hl).2.1)
  have hc : M.Coprime P := Nat.coprime_prod_right_iff.mpr fun l hl ↦ (hs l hl).2.2.2
  have hl := TauCeti.Real.logIntegral_nonneg hx
  have h' := h (predecessorPrimes a M X) P hsq (fun _ ↦ 1) (fun q ↦ q-1)
    residueWeight (fun _ _ ↦ zero_le_one) (TauCeti.Real.logIntegral X/M.totient) _ (by positivity)
    hy hg (by rw [he]; exact fun l hl ↦ (hs l hl).2.2.1) u hu
  rw [he,progression_sifted a M X (fun l hl ↦ (hs l hl).1)] at h'
  exact h'.trans (add_le_add le_rfl (progression_error ha hm hc hx hy'))

end MersennePrimes
