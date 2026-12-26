module

public import MersennePrimes.JointFiber
public import MersennePrimes.RadicalNorm
public import MersennePrimes.RadicalFrobenius
import Mathlib.Tactic

/-! Finite fibers and the exact cardinality for the two splitting tests. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

theorem jointFiber_finite (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (q : ℕ) :
    (jointFiber K q).Finite := by
  by_cases h : q.Prime
  · exact Set.finite_of_ncard_ne_zero (jointFiber_size K h).1.ne'
  refine Set.finite_empty.subset fun v hv ↦ ?_
  exact (h ((show jointBelow v = q from hv) ▸ jointBelow_prime v)).elim

@[expose] def jointRows (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (q : ℕ) :=
  (jointFiber_finite K q).toFinset

theorem mem_jointRows {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {q : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} : v ∈ jointRows K q ↔ jointBelow v = q := by
  exact Set.Finite.mem_toFinset _

theorem jointRows_size (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) :
    0 < (jointRows K q).card ∧ (jointRows K q).card ≤ Module.finrank ℚ K := by
  rw [jointRows,← Set.ncard_eq_toFinset_card _ (jointFiber_finite K q)]
  exact jointFiber_size K hq

theorem jointRows_split {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hq₂ : 2 < q) (hnq : n < q) (ht : jointTest n r q) :
    (jointRows K q).card = Module.finrank ℚ K := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv⟩ := card_pos.mp (jointRows_size K hq).1
  let _ := (jointBelow_iff v q).mp (mem_jointRows.mp hv)
  have he := radicalPair_unramified hn hr hd hk hq hq₂ hnq v.asIdeal
  have hp := radicalPair_norm hn hr hd hk hq hq₂ hnq ht v.asIdeal
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := by
    apply (pow_right_strictMono₀ hq.one_lt).injective
    change q ^ v.asIdeal.inertiaDeg ℤ = q^1
    rw [Ideal.pow_inertiaDeg q v.asIdeal,hp,pow_one]
  rw [jointRows,← Set.ncard_eq_toFinset_card _ (jointFiber_finite K q)]
  have hc := jointFiber_formula K hq
  rwa [he,Ideal.inertiaDegIn_eq_inertiaDeg _ v.asIdeal Gal(K/ℚ),hf,one_mul,mul_one] at hc

end MersennePrimes
