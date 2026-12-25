module

public import MersennePrimes.RootCapacity
import Mathlib.Tactic

/-! Control both the lower endpoint and its entire logarithmic charge. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem rootLower_small {u ε : ℝ} (hu : 0 < u) (hv : u < 1) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ rootLower u x ∧ rootLower u x ≤ ε*x^2 ∧
      rootLower u x*log (rootLower u x) ≤ ε*x^2 := by
  have hh := (isLittleO_log_rpow_atTop (sub_pos.mpr hv)).bound
    (by positivity : 0 < ε/24)
  filter_upwards [hh,eventually_ge_atTop (8:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x he hx hl
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hw := one_le_rpow hx1 hu.le
  have hz : x ≤ rootLower u x := by
    unfold rootLower
    nlinarith
  have hz0 := hx0.trans_le hz
  have hs : rootLower u x ≤ x^3 := by
    unfold rootLower
    have := Real.rpow_le_self_of_one_le hx1 hv.le
    calc
      _ ≤ x*x*x := mul_le_mul (mul_le_mul_of_nonneg_right hx hx0.le) this
        (by positivity) (by positivity)
      _ = _ := by ring
  have hi := log_le_log hz0 hs
  rw [log_pow] at hi
  push_cast at hi
  rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hx0,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  have hk : rootLower u x*log (rootLower u x) ≤ ε*x^2 := by
    refine (mul_le_mul_of_nonneg_left hi hz0.le).trans ?_
    unfold rootLower
    linarith [mul_le_mul_of_nonneg_left he hx0.le]
  exact ⟨hx1.trans hz,(le_mul_of_one_le_right hz0.le (hl.trans (log_le_log hx0 hz))).trans
    hk,hk⟩

theorem root_deficit_quadratic {c C : ℝ} (hc : 0 < c) (hC : c < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ d : ℕ, d ∣ mersenne p →
      (d.primeFactors.card:ℝ)*log (c*(p:ℝ)^2) - log d ≤
        C*(p/log p) := by
  obtain ⟨D,hD,hD'⟩ := exists_between ((one_lt_div hc).mpr hC)
  have hd0 := zero_lt_one.trans hD
  obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_one hd0).mpr hD)
  have hu0 := (by positivity : 0 < 1/D).trans hu
  let ε := min c (C/D-c)
  have he : 0 < ε := lt_min hc (sub_pos.mpr ((lt_div_iff₀ hd0).mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hD')))
  have hK : D*(ε+c) ≤ C := by
    rw [← le_div_iff₀' hd0]
    linarith [show ε ≤ C/D-c from min_le_right _ _]
  filter_upwards [rootLower_uniform hu0 ((div_lt_iff₀ hd0).mp hu),
    tendsto_natCast_atTop_atTop.eventually (rootLower_small hu0 hu' he)]
    with p hu h hp d hdiv
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have ht := h.2.1.trans (mul_le_mul_of_nonneg_right (show ε ≤ c from min_le_left _ _)
    (sq_nonneg _))
  refine (root_deficit_bound hp.pos hdiv h.1 ht (fun t h _ ↦ hu hp t h)).trans ?_
  calc
    _ ≤ D/((p:ℝ)*log p)*(ε*(p:ℝ)^2+c*(p:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h.2.2 _) (by positivity)
    _ = D*(ε+c)*(p/log p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

end MersennePrimes
