module

public import MersennePrimes.JointGroup
import Mathlib.Tactic

/-! Rational prime weights and exact agreement above the square root. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Real Finset

open scoped Classical

@[expose] def jointWeight (n r : ℕ) (f : ℝ → ℝ) (x : ℝ) (q : ℕ) :=
  if jointTest n r q then log (q:ℝ) * f ((q:ℝ)/x) else 0

@[expose] def jointPrimeTheta (n r : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ q ∈ Nat.primesLE ⌊3*x⌋₊, jointWeight n r f x q

theorem jointWeight_bound (n r : ℕ) {f : ℝ → ℝ} {F x : ℝ} (hf : jointBump f F)
    {q : ℕ} (hq : q.Prime) (hu : (q:ℝ) ≤ 3*x) :
    0 ≤ jointWeight n r f x q ∧ jointWeight n r f x q ≤ log (3*x)*F := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hl := log_nonneg hp
  have hs := hf.2.2 ((q:ℝ)/x)
  unfold jointWeight
  split
  · exact ⟨mul_nonneg hl hs.1,mul_le_mul (log_le_log (by linarith) hu) hs.2 hs.1
      (log_nonneg (hp.trans hu))⟩
  exact ⟨le_rfl,mul_nonneg (log_nonneg (hp.trans hu)) hf.1⟩

theorem jointGroup_large {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n r q : ℕ}
    (hn : 2 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hnq : n < q) {f : ℝ → ℝ} (hf : Function.support f ⊆ Set.Ioo 0 3)
    {x : ℝ} (hx : 2 ≤ x) (hu : 3*x < (q:ℝ)^2) :
    jointGroup K f x q = (Module.finrank ℚ K:ℝ) * jointWeight n r f x q := by
  have hq₂ := hn.trans hnq
  have hn₀ : 0 < n := by omega
  unfold jointGroup jointWeight
  split
  next ht =>
    have he (v) (hv : v ∈ jointRows K q) :
        jointProfile f x (Ideal.absNorm v.asIdeal) = log (q:ℝ) * f ((q:ℝ)/x) := by
      let _ := (jointBelow_iff v q).mp (mem_jointRows.mp hv)
      rw [radicalPair_norm hn₀ hr hd hk hq hq₂ hnq ht v.asIdeal]
      exact jointProfile_single hf hx hq.one_lt hu
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,jointRows_split hn₀ hr hd hk hq hq₂ hnq ht]
  next ht =>
    rw [mul_zero]
    refine sum_eq_zero fun v hv ↦ ?_
    have he := mem_jointRows.mp hv
    let _ := (jointBelow_iff v q).mp he
    have hu' := jointBelow_norm v
    rw [he] at hu'
    have hne : Ideal.absNorm v.asIdeal ≠ q := fun heq ↦
      ht (radicalPair_test hn₀ hr hd hk hq hq₂ hnq v.asIdeal heq)
    exact jointProfile_zero hf hx (hq.one_lt.trans_le hu'.1)
      (hu.trans_le (by exact_mod_cast hu'.2.resolve_left hne))

end MersennePrimes
