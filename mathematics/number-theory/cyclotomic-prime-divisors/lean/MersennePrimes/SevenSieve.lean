module

public import MersennePrimes.SevenProgression
import Mathlib.Tactic

/-! A lower and upper sieve in the progression seven modulo eight, with all errors retained. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction

@[expose] def sevenSift (X : ℝ) (S : Finset ℕ) :=
  (sevenPrimes X).filter fun q ↦ ∀ l ∈ S, ¬ l ∣ q-1

theorem seven_sifted (X : ℝ) {S : Finset ℕ} (hs : ∀ l ∈ S, Nat.Prime l) :
    (sevenPrimes X).siftedSum (fun _ ↦ 1)
      (fun q ↦ (q-1).gcd (∏ l ∈ S, l)) = ((sevenSift X S).card:ℝ) := by
  rw [siftedSum,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext q
  rw [sevenSift,mem_filter,mem_filter,← Nat.coprime_iff_gcd_eq_one,Nat.coprime_prod_right_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun l ↦ forall_congr' fun hl ↦
    Nat.coprime_comm.trans (hs l hl).coprime_iff_not_dvd

theorem seven_error {P : ℕ} (hc : Nat.Coprime 8 P) {X : ℝ} (hx : 2 ≤ X)
    {Y : ℝ} (hy : 8*Y ≤ X^(1/4:ℝ)) :
    (∑ d ∈ P.divisors with ((d:ℕ):ℝ) ≤ Y, |(∑ q ∈ sevenPrimes X with d ∣ q-1, (1:ℝ)) -
      residueWeight d * (TauCeti.Real.logIntegral X/4)|) ≤
        ∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d := by
  let T := P.divisors.filter fun d ↦ ((d:ℕ):ℝ) ≤ Y
  have he : T.image (fun d ↦ 8*d) ⊆ Icc 1 ⌊X^(1/4:ℝ)⌋₊ := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    refine mem_Icc.mpr ⟨Nat.mul_pos (by decide : 0 < 8) (Nat.pos_of_mem_divisors h₁),Nat.le_floor ?_⟩
    push_cast
    linarith
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun d _ _ ↦ maxPiModError_nonneg X d))
  rw [sum_image (by intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hab)]
  refine sum_le_sum fun d hd ↦ sevenRemainder hx (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
    (hc.of_dvd_right (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)

theorem seven_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y u : ℝ}, 2 ≤ X → 2 ≤ Y → 1 ≤ u → 8*Y^u ≤ X^(1/4:ℝ) →
      ∀ {S : Finset ℕ}, (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ Y) →
      |((sevenSift X S).card:ℝ) - TauCeti.Real.logIntegral X/4 * ∏ l ∈ S, (1-residueWeight l)| ≤
        C * u^(-u/2) * (TauCeti.Real.logIntegral X/4) * (∏ l ∈ S, (1-residueWeight l)) +
          ∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d := by
  have ht := residue_dimension (P := 1) (by simp)
  obtain ⟨C,hC,h⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι := ℕ) ht.1 ht.2.1
  refine ⟨C,hC,fun {X Y u} hx hy hu hy' {S} hs ↦ ?_⟩
  let P := ∏ l ∈ S, l
  have he : P.primeFactors = S := Nat.primeFactors_prod fun l hl ↦ (hs l hl).1
  have hsq : Squarefree P := by simpa only [he] using Nat.squarefree_prod_primeFactors P
  have hg := residue_dimension (P := P) (by rw [he]; exact fun l hl ↦ (hs l hl).2.1)
  have hc : Nat.Coprime 8 P := by
    rw [show (8:ℕ) = 2^3 by decide,Nat.coprime_pow_left_iff (by decide : 0 < 3)]
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    have hh := hs l hl
    exact (Nat.coprime_of_lt_prime (by decide : (2:ℕ) ≠ 0) hh.2.1 hh.1).symm
  have hl := TauCeti.Real.logIntegral_nonneg hx
  have h' := h (sevenPrimes X) P hsq (fun _ ↦ 1) (fun q ↦ q-1)
    residueWeight (fun _ _ ↦ zero_le_one) (TauCeti.Real.logIntegral X/4) _ (by positivity)
    hy hg (by rw [he]; exact fun l hl ↦ (hs l hl).2.2) u hu
  rw [he,seven_sifted X (fun l hl ↦ (hs l hl).1)] at h'
  exact h'.trans (add_le_add le_rfl (seven_error hc hx hy'))

end MersennePrimes
