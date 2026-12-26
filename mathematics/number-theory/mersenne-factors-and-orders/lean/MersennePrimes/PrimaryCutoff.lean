module

public import MersennePrimes.PrimaryParts
import Mathlib.Tactic

/-! Uniform logarithmic capacity at every fixed multiple of the square of the index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem quadratic_log_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ log (c*x^2)/log x) atTop (𝓝 2) := by
  have he : Tendsto (fun x : ℝ ↦ log c/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hu := he.add_const 2
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 := zero_lt_one.trans hx
  rw [log_mul hc.ne' (by positivity),log_pow,add_div,mul_div_cancel_right₀ _ (log_pos hx).ne']
  norm_num

theorem quadratic_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c*x^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).const_mul_atTop hc

theorem cappedFactors_log_upper {c C : ℝ} (hc : 0 < c) (hC : 2*c < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ((cappedFactors p (c*(p:ℝ)^2)).card:ℝ) * log (c*(p:ℝ)^2) < C*p := by
  let B := (c+C/2)/2
  have hB : c < B := by unfold B; linarith
  have hB' : B*2 < C := by unfold B; linarith
  have ht := ((quadratic_log_ratio hc).const_mul B).eventually (gt_mem_nhds hB')
  filter_upwards [cappedFactors_quadratic hc hB,tendsto_natCast_atTop_atTop.eventually ht,
    tendsto_natCast_atTop_atTop.eventually ((quadratic_atTop hc).eventually
      (eventually_gt_atTop 1))] with p hh he hx hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hy : 0 < log (c*(p:ℝ)^2) := log_pos hx
  change B*(log (c*(p:ℝ)^2)/log p) < C at he
  calc
    _ = ((cappedFactors p (c*(p:ℝ)^2)).card:ℝ)*log p*(log (c*(p:ℝ)^2)/log p) := by
      field_simp
    _ ≤ B*p*(log (c*(p:ℝ)^2)/log p) :=
      mul_le_mul_of_nonneg_right (hh hp).le (by positivity)
    _ < _ := by rw [mul_right_comm]; exact mul_lt_mul_of_pos_right he hp0

theorem primaryMass_mono (p : ℕ) {Y Z : ℝ} (h : Y ≤ Z) :
    primaryMass p Y ≤ primaryMass p Z := by
  have hs : primarySet p Y ⊆ primarySet p Z := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,he.trans h⟩
  refine sum_le_sum_of_subset_of_nonneg hs
    fun q hq _ ↦ log_nonneg ?_
  obtain ⟨h1,h2,_⟩ := primaryPart_bounds (mem_filter.mp hq).1
  exact_mod_cast (show 1 ≤ primaryPart p q by omega)

theorem primaryMass_quadratic {c C : ℝ} (hc : 0 < c) (hC : 2*c < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ Y : ℝ, Y ≤ c*(p:ℝ)^2 → primaryMass p Y < C*p := by
  filter_upwards [cappedFactors_log_upper hc hC,
    tendsto_natCast_atTop_atTop.eventually ((quadratic_atTop hc).eventually
      (eventually_ge_atTop 1))] with p hh hx hp Y hy
  exact (primaryMass_mono p hy).trans_lt ((primaryMass_bound p hx).trans_lt (hh hp))

end MersennePrimes
