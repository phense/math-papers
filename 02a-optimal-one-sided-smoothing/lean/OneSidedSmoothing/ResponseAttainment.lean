module

public import OneSidedSmoothing.ResponseGain

/-!
# Attainment by compactness of the original competitors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {a b : ℝ}

def Attains (p v : ℝ → ℝ) :=
  Direction v ∧ Q p v + ell p v = -coefficient

theorem cost_bound (hp : Best p) (hv : Direction v) :
    -coefficient ≤ Q p v + ell p v := by
  rw [coefficient_eq hp]
  exact gain_le_cost hp hv

theorem recovery_sample (hp : Best p) (R : ℝ) (ha : 0 < a) :
    ∃ s : Sample p, R ≤ s.L ∧ 2000000000000 ≤ s.L ∧ s.score ≤ -coefficient+a := by
  apply low_sample hp _ R
  intro hn
  have hh := comparison_order hn ((exact_gain hp) _ (half_pos ha)).2
  linarith only [hh,ha]

theorem attains (hp : Best p) : ∃ v, Attains p v := by
  choose s hs hL hb using fun n : ℕ ↦
    recovery_sample hp n (show 0 < ((n:ℝ)+1)⁻¹ by positivity)
  have ht := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hm (n : ℕ) : (s n).score ≤ -coefficient+1 :=
    (hb n).trans (add_le_add_right (inv_le_one_of_one_le₀ (by simp)) _)
  have he (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, (s n).score ≤ -coefficient+ε := by
    filter_upwards [hd.eventually (gt_mem_nhds he)] with n hn
    exact (hb n).trans (add_le_add_right hn.le _)
  obtain ⟨v,hv,h⟩ := lower_limit (s := s) hp ht
    (fun n ↦ (s n).coercive hp (hL n) (hm n)) he
  exact ⟨v,hv,h.antisymm (cost_bound hp hv)⟩

theorem attains_iff (hp : Best p) (hv : Direction v) :
    Attains p v ↔ ∀ w, Direction w → Q p v + ell p v ≤ Q p w + ell p w := by
  constructor
  · intro h w hw
    exact h.2.trans_le (cost_bound hp hw)
  · intro h
    obtain ⟨w,hw⟩ := attains hp
    exact ⟨hv,le_antisymm ((h w hw.1).trans_eq hw.2) (cost_bound hp hv)⟩

end Response

end MathPapers.OneSidedSmoothing
