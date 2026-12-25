module

public import MersennePrimes.JointScale
public import MersennePrimes.JointError
public import MersennePrimes.RadicalHeight
import Mathlib.Tactic

/-! The precise smoothed estimate for sieving a full index and the transfer that supplies it. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Real Finset

@[expose] def JointEnvelope (f : ℝ → ℝ) (M C : ℝ) : Prop :=
  ∀ m t j n : ℕ, radicalChoice m t j → 2 < n → m ∣ n →
    ∀ x : ℝ, 2 ≤ x → (n:ℝ) ≤ √(3*x) →
    |jointPrimeTheta n (t*j) f x - x*M/((n.totient:ℝ)*t)| ≤
      C*x^(1-jointLoss)*((n.totient:ℝ)*t)

@[expose] def JointDensity : Prop :=
  ∃ (f : ℝ → ℝ) (F M C : ℝ), jointBump f F ∧ (∀ t ∈ Set.Icc (1:ℝ) 2, 1 ≤ f t) ∧
    0 < C ∧ JointEnvelope f M C

theorem jointBump_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ Set.Ioo 0 3) (hn : ∀ t : ℝ, 0 ≤ f t) :
    ∃ F, jointBump f F := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).bddAbove_image hf.continuousOn
  refine ⟨max 0 B,le_max_left _ _,hs,fun t ↦ ⟨hn t,?_⟩⟩
  by_cases ht : f t = 0
  · rw [ht]
    exact le_max_left _ _
  exact (hB ⟨t,Set.Ioo_subset_Icc_self (hs ht),rfl⟩).trans (le_max_right _ _)

set_option maxHeartbeats 600000 in
theorem jointEnvelope_of_ideal {f : ℝ → ℝ} {F C M : ℝ} (hf : jointBump f F) (hC : 0 < C)
    (hi : ∀ (m t j n : ℕ) (K : Type) [Field K] [NumberField K],
      radicalChoice m t j → 2 < n → m ∣ n → radicalPair n (t*j) K →
      ∀ x : ℝ, 2 ≤ x →
      |(∑' v : HeightOneSpectrum (𝓞 K), jointProfile f x (Ideal.absNorm v.asIdeal)) - x*M| ≤
        C*x^(1-jointLoss)*(log |(NumberField.discr K:ℝ)| + (n.totient:ℝ)*t)) :
    JointEnvelope f M (12*F+4*C) := by
  intro m t j n h hn hd x hx hns
  have hn' : 0 < n := by omega
  obtain ⟨K,i,jK,hk,he⟩ := radicalPair_exists h hn' hd
  have hr := radicalChoice_pos h
  have ht := h.2.2.1.trans hd
  let _ := radicalPair_galois hn' hr ht hk
  have hs := jointPrime_error hn hr ht hk hf hx hns
  have hu := radicalPair_discriminant h hn' hd hk
  have hD : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  rw [he,Nat.cast_mul] at hs hu hD
  exact jointScale_normalize hx hD hf.1 hC hu (hi m t j n K h hn hd hk x hx) hs

end MersennePrimes
