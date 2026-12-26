module

public import MersennePrimes.PoolPowers
public import MersennePrimes.PoolProjection
import Mathlib.Tactic

/-! Each retained prime lies in a layer with a second distinct primitive divisor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def poolWitness (η δ θ X : ℝ) (n q : ℕ) : Prop :=
  X^(1/2+δ) < n ∧ (n:ℝ) < X ∧ 1 < n ∧ Odd n ∧ Squarefree n ∧
  freeThrough (X^η) n ∧ n.primeFactors.card ≤ ⌊1/η⌋₊ ∧ n.Coprime (mersenne n) ∧
  q.Prime ∧ q ≡ 7 [MOD 8] ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧ (q:ℝ) < (n:ℝ)^(2-δ) ∧
  q ∈ primitiveLayer n ∧ q ∣ Nat.cyclotomicEval n 2 ∧
  (q:ℝ)*(2:ℝ)^(θ*n) < Nat.cyclotomicEval n 2 ∧
  ∃ r : ℕ, r.Prime ∧ r ∣ Nat.cyclotomicEval n 2 ∧ r ≠ q

theorem primitive_pool_witness {η δ θ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (hu : δ ≤ 1/4) (ht : θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ q ∈ primitivePool η δ X, poolWitness η δ θ X (factorOrder q) q := by
  filter_upwards [eventually_ge_atTop (8:ℝ),primitive_threshold hη,primitive_power hd hu,
    rough_cyclotomic_large hη (β := 1/2+δ) (by linarith) ht] with X hx h2 hq' hl q hq
  have hx0 : 0 < X := by linarith
  obtain ⟨hg,hc⟩ := mem_filter.mp hq
  obtain ⟨hp,hxq,hqx,h7⟩ := (mem_sevenDyad hx0.le).mp (seven_gap_dyad hx0.le hg)
  obtain ⟨ha,hb,hn,ho,hdn,hm,hq⟩ := seven_gap_order hx hg
  obtain ⟨hn0,_,hs,hf⟩ := (mem_roughParts hx0.le).mp hm
  have hdq := primitiveLayer_cyclotomic hn0 hq
  refine ⟨ha,hb,hn,ho,hs,hf,roughParts_card_bound hη (by linarith : 1 < X) hm,
    mersenne_coprime_dvd hc hdn,hp,h7,hxq,hqx,hqx.trans_lt (hq' _ ha),hq,hdq,
    (mul_le_mul_of_nonneg_right hqx (by positivity)).trans_lt (hl _ hm ha.le),?_⟩
  have hP := Nat.minFac_prime hn.ne'
  have hj := h2 _ (hf _ hP (Nat.minFac_dvd _))
  have hk : (q:ℝ)+1 < (2:ℝ)^(factorOrder q).minFac := by linarith
  exact small_prime_second (Nat.cyclotomicEval_pos (by decide : 1 < (2:ℕ))) hP.two_le hp hdq
    (by exact_mod_cast hk) (cyclotomic_rough_minus hn hs
      (fun p h₁ h₂ ↦ Nat.minFac_le_of_dvd h₁.two_le h₂))

theorem poolWitness_primitive {η δ θ X : ℝ} {n q : ℕ} (h : poolWitness η δ θ X n q) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.cyclotomicEval n 2 → Nat.IsZsigmondyPrime 2 n p := by
  obtain ⟨_,_,hn,_,_,_,_,hc,_⟩ := h
  exact fun _ ↦ cyclotomic_primitive (by omega) hc

end MersennePrimes
