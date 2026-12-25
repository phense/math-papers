module

public import MersennePrimes.RadicalResidue
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-! Rational fibers of prime ideals and their sizes in a Galois field. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

@[expose] def jointBelow {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)

@[expose] def jointFiber (K : Type*) [Field K] [NumberField K] (q : ℕ) :=
  {v : HeightOneSpectrum (𝓞 K) | jointBelow v = q}

theorem jointBelow_prime {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : (jointBelow v).Prime := by
  let _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

theorem jointBelow_iff {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (q : ℕ) :
    jointBelow v = q ↔ v.asIdeal.LiesOver (Ideal.span {(q:ℤ)}) := by
  constructor
  · intro h
    rw [← h]
    exact Int.liesOver_span_absNorm _
  · intro h
    unfold jointBelow
    rw [← v.asIdeal.over_def (Ideal.span {(q:ℤ)}),Ideal.absNorm_span_natCast]
    simp

theorem jointBelow_norm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    jointBelow v ≤ Ideal.absNorm v.asIdeal ∧
      (Ideal.absNorm v.asIdeal = jointBelow v ∨ (jointBelow v)^2 ≤ Ideal.absNorm v.asIdeal) := by
  have hp := (jointBelow_prime v).one_lt.le
  let _ := (jointBelow_iff v (jointBelow v)).mp rfl
  have hf := Ideal.inertiaDeg_pos v.asIdeal ℤ
  rw [← Ideal.pow_inertiaDeg (jointBelow v) v.asIdeal]
  refine ⟨le_self_pow₀ hp hf.ne',?_⟩
  by_cases h : v.asIdeal.inertiaDeg ℤ = 1
  · exact Or.inl (by rw [h,pow_one])
  exact Or.inr (Nat.pow_le_pow_right (by omega) (by omega))

theorem jointFiber_formula (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) :
    (jointFiber K q).ncard * ((Ideal.span {(q:ℤ)}).ramificationIdxIn (𝓞 K) *
      (Ideal.span {(q:ℤ)}).inertiaDegIn (𝓞 K)) = Module.finrank ℚ K := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hne : Ideal.span {(q:ℤ)} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr
    (by exact_mod_cast hq.ne_zero)
  have he : jointFiber K q = {v : HeightOneSpectrum (𝓞 K) |
      v.asIdeal ∣ (Ideal.span {(q:ℤ)}).map (algebraMap ℤ (𝓞 K))} := by
    ext v
    exact (jointBelow_iff v q).trans (Ideal.liesOver_iff_dvd_map v.isPrime.ne_top)
  have hc : (jointFiber K q).ncard = ((Ideal.span {(q:ℤ)}).primesOver (𝓞 K)).ncard := by
    rw [he]
    exact Set.ncard_congr' (HeightOneSpectrum.equivPrimesOver (𝓞 K) hne)
  rw [hc,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(K/ℚ),
    IsGalois.card_aut_eq_finrank]

theorem jointFiber_size (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) : 0 < (jointFiber K q).ncard ∧
      (jointFiber K q).ncard ≤ Module.finrank ℚ K := by
  have he := jointFiber_formula K hq
  have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact ⟨Nat.pos_of_dvd_of_pos ⟨_,he.symm⟩ hp,Nat.le_of_dvd hp ⟨_,he.symm⟩⟩

end MersennePrimes
