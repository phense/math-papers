module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Elementary first moments of primes

These identities hold at the jumps and are shared by both sampling
arguments. They require no explicit formula or prime comparison.
-/

@[expose] public section
open Real Set MeasureTheory Chebyshev
open scoped Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def moment (x : ℝ) : ℝ :=
  ∑ p ∈ ⌊x⌋₊.primesLE, ((p:ℝ)-1) * log p

theorem theta_primitive {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, theta t) = ∑ p ∈ ⌊x⌋₊.primesLE, log p * (x-p) := by
  let S := ⌊x⌋₊.primesLE
  let g (p : ℕ) := (Ici (p:ℝ)).indicator (fun _ : ℝ => log p)
  have he (t : ℝ) (ht : t ∈ Icc 0 x) : theta t = ∑ p ∈ S, g p t := by
    have hu : ⌊t⌋₊.primesLE = S.filter (fun p : ℕ => (p:ℝ) ≤ t) := by
      ext p
      rw [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff ht.1]
      exact ⟨fun h => ⟨⟨(Nat.le_floor_iff hx).mpr (h.1.trans ht.2),h.2⟩,h.1⟩,
        fun h => ⟨h.2,h.1.2⟩⟩
    rw [theta_eq_sum_primesLE,hu,Finset.sum_filter]
    simp only [g,Set.indicator_apply,mem_Ici]
  have hi (p : ℕ) (_ : p ∈ S) : IntervalIntegrable (g p) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (integrableOn_const (measure_Icc_lt_top.ne)).indicator measurableSet_Ici
  rw [intervalIntegral.integral_congr (show EqOn theta (fun t => ∑ p ∈ S, g p t)
    (uIcc 0 x) by rw [uIcc_of_le hx]; exact fun t => he t),
    intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpx : (p:ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp hp).1
  have hset : Icc (0:ℝ) x ∩ Ici (p:ℝ) = Icc (p:ℝ) x :=
    by ext t; simp; grind [Nat.cast_nonneg]
  rw [intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  unfold g
  rw [setIntegral_indicator measurableSet_Ici,hset,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpx,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

/-- A relation between the recovered moment and the unsmoothed
Chebyshev function, exact at every jump. -/
theorem moment_eq {x : ℝ} (hx : 0 ≤ x) :
    moment x = (x-1)*theta x - (∫ t in (0:ℝ)..x, theta t) := by
  rw [moment,theta_primitive hx,theta_eq_sum_primesLE,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

end
end MathPapers.VonKochPrimeError.Single
