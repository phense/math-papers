module

public import MersennePrimes.PrimaryTotal
import Mathlib.Tactic

/-! All but a vanishing fraction of the logarithm lies above any subquadratic threshold. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem primaryMass_negligible {Y : ℕ → ℝ}
    (hy : Tendsto (fun p ↦ Y p/(p:ℝ)^2) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → primaryMass p (Y p) < ε*log (mersenne p) := by
  let c := ε*log 2/4
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < c := by unfold c; positivity
  have hu : 2*c < ε*log 2 := by unfold c; nlinarith
  filter_upwards [primaryMass_relative hc hu,hy.eventually (gt_mem_nhds hc)] with p hh hx hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  exact hh hp (Y p) ((div_lt_iff₀ (by positivity : 0 < (p:ℝ)^2)).mp hx).le

theorem primaryMass_limit {Y : ℕ → ℝ}
    (hy : Tendsto (fun p ↦ Y p/(p:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ ↦ primaryMass p (Y p)/log (mersenne p))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  rw [eventually_inf_principal]
  filter_upwards [primaryMass_negligible hy he] with p hh hp
  change p.Prime at hp
  have ht := log_pos (show (1:ℝ) < mersenne p by exact_mod_cast one_lt_mersenne.mpr hp.one_lt)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (primaryMass_nonneg _ _) ht.le),
    div_lt_iff₀ ht]
  exact hh hp

theorem primaryMass_tail_limit {Y : ℕ → ℝ}
    (hy : Tendsto (fun p ↦ Y p/(p:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ ↦
      (∑ q ∈ (mersenne p).primeFactors with Y p < (primaryPart p q:ℝ),
        log (primaryPart p q))/log (mersenne p)) (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 1) := by
  have hu := (primaryMass_limit hy).const_sub 1
  rw [sub_zero] at hu
  refine hu.congr' ?_
  rw [Filter.EventuallyEq,eventually_inf_principal]
  filter_upwards with p hp
  change p.Prime at hp
  have ht := log_pos (show (1:ℝ) < mersenne p by exact_mod_cast one_lt_mersenne.mpr hp.one_lt)
  rw [sub_eq_iff_eq_add,← add_div,eq_div_iff ht.ne',one_mul]
  unfold primaryMass primarySet
  rw [← primaryMass_total hp.pos,← sum_filter_add_sum_filter_not
    (s := (mersenne p).primeFactors) (fun q ↦ (primaryPart p q:ℝ) ≤ Y p)]
  simp only [not_le,add_comm]

end MersennePrimes
