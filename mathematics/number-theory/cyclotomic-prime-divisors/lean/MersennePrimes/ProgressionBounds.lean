module

public import MersennePrimes.ProgressionFilter
public import MersennePrimes.SevenWindow
import Mathlib.Tactic

/-! A common positive sifting exponent for all fixed reduced residue classes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter ArithmeticFunction

theorem progression_level (M : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X^(1/(8*u)) ∧ M*(X^(1/(8*u)))^u ≤ X^(1/4:ℝ) := by
  have hp := zero_lt_one.trans_le hu
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop
    (by positivity : 0 < 1/(8*u))).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually (eventually_ge_atTop (M:ℝ))]
    with X hx h h'
  refine ⟨h,?_⟩
  rw [← Real.rpow_mul hx.le,show 1/(8*u)*u = 1/8 by field_simp]
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ X^(1/8:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hx]
  norm_num

theorem progression_rescale {C V E L N F A : ℝ} (hf : 0 < F) (hv : 0 ≤ V)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hc : C ≤ 1/100)
    (h1 : 99/100*A ≤ L) (h2 : L ≤ 101/100*A)
    (he : |N-L/F*V| ≤ C*(L/F)*V+E) :
    7/8*A*V-F*E ≤ F*N ∧ F*N ≤ 9/8*A*V+F*E := by
  have hh := he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (div_nonneg hl hf.le)) hv) le_rfl)
  have he' := mul_le_mul_of_nonneg_left hh hf.le
  rw [← abs_of_pos hf,← abs_mul,abs_of_pos hf,mul_sub,mul_add,
    show F*(L/F*V) = L*V by field_simp,
    show F*(1/100*(L/F)*V) = 1/100*L*V by field_simp] at he'
  have h₁ := mul_le_mul_of_nonneg_right h1 hv
  have h₂ := mul_le_mul_of_nonneg_right h2 hv
  constructor <;> linarith only [mul_nonneg ha hv,h₁,h₂,(abs_le.mp he').1,(abs_le.mp he').2]

theorem progression_bounds :
    ∃ η B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ ∀ a M : ℕ, a.Coprime M → 0 < M →
      ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η ∧ M.Coprime l) →
        7/8*(X/log X)*sevenProduct S - (M.totient:ℝ)*(B*(X/(log X)^3)) ≤
          M.totient*((progressionSift a M X S).card:ℝ) ∧
        M.totient*((progressionSift a M X S).card:ℝ) ≤
          9/8*(X/log X)*sevenProduct S + (M.totient:ℝ)*(B*(X/(log X)^3)) := by
  obtain ⟨C,hC,h⟩ := progression_sieve
  obtain ⟨u,_,hu,_,_,hcu,_⟩ := seven_level hC
  obtain ⟨B,hB,hb⟩ := seven_bombieri
  have hp := zero_lt_one.trans_le hu
  refine ⟨1/(8*u),B,by positivity,(div_le_one (by positivity)).mpr (by linarith),hB,
    fun a M ha hm ↦ ?_⟩
  filter_upwards [progression_level M hu,hb,seven_main,eventually_ge_atTop (2:ℝ)]
    with X hy he hc hx S hs
  have hv := seven_product_nonneg (S := S) (fun l hl ↦ ⟨(hs l hl).1,(hs l hl).2.1⟩)
  exact progression_rescale (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)) hv
    (TauCeti.Real.logIntegral_nonneg hx) (div_nonneg (by linarith) (log_nonneg (by linarith)))
    hcu hc.1 hc.2 ((h ha hm hx hy.1 hu hy.2 hs).trans (add_le_add le_rfl he))

end MersennePrimes
