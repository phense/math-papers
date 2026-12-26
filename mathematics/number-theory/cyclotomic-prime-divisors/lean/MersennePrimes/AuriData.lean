module

public import MersennePrimes.AuriGrowth
public import MersennePrimes.PoolPowers
import Mathlib.Tactic

/-! The complete quantitative data attached to every surviving odd index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fourWitness (η δ θ X : ℝ) (n q : ℕ) : Prop :=
  X^(1/2+δ) < n ∧ 4*(n:ℝ) < 2*X ∧ 1 < n ∧ Odd n ∧ Squarefree n ∧
  freeThrough (X^η) n ∧ n.primeFactors.card ≤ ⌊1/η⌋₊ ∧ (4*n).Coprime (mersenne (4*n)) ∧
  q.Prime ∧ q ≡ 5 [MOD 32] ∧ q ≡ 2 [MOD 3] ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧
  (q:ℝ) < (n:ℝ)^(2-δ) ∧ Nat.IsZsigmondyPrime 2 (4*n) q ∧
  3 ≤ (Nat.cyclotomicEval (4*n) 2).primeFactors.card ∧
  ∀ σ : ℤ, σ^2 = 1 → 2*X*(2:ℝ)^(θ*n) < auriPart σ n

theorem four_witness {η δ θ : ℝ} (hη : 0 < η) (hd : 0 < δ)
    (hu : δ ≤ 1/4) (ht : θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ n ∈ fiveIndices η δ X, ∃ q, fourWitness η δ θ X n q := by
  filter_upwards [five_pool_three hη hd,primitive_power hd hu,
    rough_auri_large hη (by positivity : 0 < 1/2+δ) ht,eventually_ge_atTop (16:ℝ),
    (tendsto_rpow_atTop (half_pos hd)).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 3)] with X h3 hq' hl hx h4 hz n h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have hx0 : 0 ≤ X := by linarith
  have hx8 : 8 ≤ X := by linarith
  have hg := five_pool_gap hq
  have hc := five_gap_clean hg
  have hq0 := (mem_filter.mp hc).1
  obtain ⟨hp,hxq,hqx,h32,_⟩ := (mem_progressionDyad hx0).mp hq0
  obtain ⟨ha,_,hn,ho,hdn,hm,hc',hpr⟩ := five_gap_order hx h4 hg
  obtain ⟨_,_,hs,hf⟩ := (mem_roughParts hx0).mp hm
  obtain ⟨_,_,_,_,he,_,_,hp',_⟩ := five_quarter hx8 hq0
  have hb : 4*(oddQuarterOrder q:ℝ) < q := by
    have := Nat.le_of_dvd hp' hdn
    exact_mod_cast (show 4*oddQuarterOrder q < q by omega)
  exact ⟨q,ha,hb.trans_le hqx,hn,ho,hs,hf,roughParts_card_bound hη (by linarith) hm,
    hc',hp,h32,five_mod_three hx8 hz hc,hxq,hqx,hqx.trans_lt (hq' _ ha),hpr,h3 _ hq,
    hl _ hm ho ha.le⟩

end MersennePrimes
