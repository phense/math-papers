module

public import MersennePrimes.DivisorIntegral
public import MersennePrimes.MissProduct
import Mathlib.Tactic

/-! A logarithmic deficit bound for the actual number of primary components. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology MeasureTheory

theorem divisorKernel_sum (p : ℕ) (t : ℝ) :
    ∑ q ∈ (mersenne p).primeFactors, divisorKernel q t =
      ((cappedFactors p t).card:ℝ)/t := by
  simp only [divisorKernel,← sum_filter,sum_const,nsmul_eq_mul,cappedFactors,div_eq_mul_inv]

theorem shifted_deficit_integral {p d : ℕ} (hp : 0 < p) (hd : d ∣ mersenne p) {L Y : ℝ}
    {a : ℝ} (hl0 : 0 < L) (ha : a ≤ log L) (hy : L ≤ Y)
    (hq : ∀ q ∈ d.primeFactors, a ≤ log q) :
    (d.primeFactors.card:ℝ)*log Y-log d ≤
      ((cappedFactors p L).card:ℝ)*(log L-a) +
      ∫ t : ℝ in L..Y, ((cappedFactors p t).card:ℝ)/t := by
  have hm := mersenne_pos.mpr hp
  have hd0 := Nat.pos_of_dvd_of_pos hd hm
  let f (q : ℕ) := (if (q:ℝ) ≤ L then log L-a else 0) +
    ∫ t : ℝ in L..Y, divisorKernel q t
  have hh (q : ℕ) (h : q ∈ d.primeFactors) : log Y-log q ≤ f q :=
    divisorKernel_shift hl0 hy (Nat.prime_of_mem_primeFactors h).pos (hq q h)
  have hsum : ∑ q ∈ d.primeFactors, f q ≤ ∑ q ∈ (mersenne p).primeFactors, f q := by
    refine sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hd hm.ne') fun q _ _ ↦ ?_
    refine add_nonneg (by split_ifs; exact sub_nonneg.mpr ha; exact le_rfl) ?_
    apply intervalIntegral.integral_nonneg hy
    intro t ht
    have ht0 := hl0.trans_le ht.1
    unfold divisorKernel
    split_ifs <;> positivity
  have he := (sum_le_sum hh).trans hsum
  have hi (q : ℕ) (_ : q ∈ (mersenne p).primeFactors) :=
    divisorKernel_integrable hl0 hy q
  unfold f at he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,← intervalIntegral.integral_finsetSum hi] at he
  simp only [divisorKernel_sum] at he
  exact (sub_le_sub_left (divisors_log_sum hd0 (S := d.primeFactors)
    (fun _ h ↦ ⟨Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h⟩)) _).trans he

theorem shifted_deficit_bound {p d : ℕ} (hp : 0 < p) (hd : d ∣ mersenne p) {L Y K : ℝ}
    {a : ℝ} (hl0 : 0 < L) (ha : a ≤ log L) (hy : L ≤ Y)
    (hq : ∀ q ∈ d.primeFactors, a ≤ log q)
    (hu : ∀ t : ℝ, L ≤ t → t ≤ Y → ((cappedFactors p t).card:ℝ) ≤ K*t) :
    (d.primeFactors.card:ℝ)*log Y-log d ≤ K*(L*(log L-a)+Y) := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ ((cappedFactors p t).card:ℝ)/t) volume L Y := by
    have he := IntervalIntegrable.sum (mersenne p).primeFactors
      (f := divisorKernel) (fun q _ ↦ divisorKernel_integrable hl0 hy q)
    have hfun : (∑ q ∈ (mersenne p).primeFactors, divisorKernel q) =
        fun t : ℝ ↦ ((cappedFactors p t).card:ℝ)/t := by
      funext t
      simp only [Finset.sum_apply]
      exact divisorKernel_sum p t
    rwa [hfun] at he
  have ht := intervalIntegral.integral_mono_on hy hi
    (intervalIntegrable_const (c := K)) (fun t h ↦
      (div_le_iff₀ (hl0.trans_le h.1)).mpr (hu t h.1 h.2))
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  have hk : 0 ≤ K*L := (Nat.cast_nonneg _).trans (hu L le_rfl hy)
  refine (shifted_deficit_integral hp hd hl0 ha hy hq).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right (hu L le_rfl hy) (sub_nonneg.mpr ha)) ht).trans
    (by linarith)

theorem root_deficit_integral {p d : ℕ} (hp : 0 < p) (hd : d ∣ mersenne p) {L Y : ℝ} (hl : 1 ≤ L) (hy : L ≤ Y) :
    (d.primeFactors.card:ℝ)*log Y-log d ≤
      ((cappedFactors p L).card:ℝ)*log L +
      ∫ t : ℝ in L..Y, ((cappedFactors p t).card:ℝ)/t := by
  simpa only [sub_zero] using shifted_deficit_integral hp hd
    (zero_lt_one.trans_le hl) (log_nonneg hl) hy (fun q h ↦
      log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le))

theorem root_deficit_bound {p d : ℕ} (hp : 0 < p) (hd : d ∣ mersenne p) {L Y K : ℝ} (hl : 1 ≤ L) (hy : L ≤ Y)
    (hu : ∀ t : ℝ, L ≤ t → t ≤ Y → ((cappedFactors p t).card:ℝ) ≤ K*t) :
    (d.primeFactors.card:ℝ)*log Y-log d ≤ K*(L*log L+Y) := by
  simpa only [sub_zero] using shifted_deficit_bound hp hd
    (zero_lt_one.trans_le hl) (log_nonneg hl) hy (fun q h ↦
      log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)) hu

end MersennePrimes
