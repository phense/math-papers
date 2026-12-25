module

public import MersennePrimes.SevenSieve
public import MersennePrimes.ResidueScale
import Mathlib.Tactic

/-! Fix a sieve level with uniformly small relative error and a summable progression error. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction Filter

theorem seven_level {C : ℝ} (hc : 0 < C) :
    ∃ u η : ℝ, 1 ≤ u ∧ 0 < η ∧ η ≤ 1 ∧ C*u^(-u/2) ≤ 1/100 ∧
      ∀ᶠ X : ℝ in atTop, 2 ≤ X^η ∧ 8*(X^η)^u ≤ X^(1/4:ℝ) := by
  let u := 2+100*C
  have hu : 2 ≤ u := by unfold u; linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  let η := 1/(8*u)
  have he : 0 < η := by unfold η; positivity
  refine ⟨u,η,hu1,he,(div_le_one (by positivity)).mpr (by linarith),?_,?_⟩
  · have hh := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : -u/2 ≤ -(1:ℝ))
    rw [Real.rpow_neg hu0.le,Real.rpow_one] at hh
    refine (mul_le_mul_of_nonneg_left hh hc.le).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ hu0]
    unfold u
    linarith
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually (eventually_ge_atTop 8)]
    with X hx h h'
  refine ⟨h,?_⟩
  rw [← Real.rpow_mul hx.le,show η*u = 1/8 by unfold η; field_simp]
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ X^(1/8:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hx]
  norm_num

theorem seven_bombieri :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      (∑ d ∈ Icc 1 ⌊X^(1/4:ℝ)⌋₊, maxPiModError X d) ≤ B*(X/(log X)^3) := by
  obtain ⟨A,_,B,hB,h⟩ := exists_bombieri_vinogradov_maxPiModError 3 (by norm_num)
  obtain ⟨X₀,_,h₀⟩ := Real.exists_threshold_rpow_log_le A (1/4) (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop (2:ℝ)] with X hx hx'
  have hh : 1 < X := by linarith
  have hp := Real.log_pos hh
  have hq : X^(1/4:ℝ) ≤ √X / (log X)^A := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h₀ X hx) (by positivity : 0 ≤ X^(1/4:ℝ))).trans_eq ?_
    rw [← Real.rpow_add (by linarith : 0 < X),Real.sqrt_eq_rpow]
    norm_num
  simpa only [Real.rpow_ofNat,mul_div_assoc] using h X hx' _ hq

theorem seven_main :
    ∀ᶠ X : ℝ in atTop, (99/100)*(X/log X) ≤ TauCeti.Real.logIntegral X ∧
      TauCeti.Real.logIntegral X ≤ (101/100)*(X/log X) := by
  filter_upwards [TauCeti.Real.logIntegral_isEquivalent_div_log.isLittleO.bound
    (by norm_num : (0:ℝ) < 1/100),eventually_gt_atTop 1] with X h hx
  have hp := log_pos hx
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (show 0 < X/log X by positivity)] at h
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem seven_product_nonneg {S : Finset ℕ} (hs : ∀ l ∈ S, l.Prime ∧ 3 ≤ l) :
    0 ≤ ∏ l ∈ S, (1-residueWeight l) := by
  apply prod_nonneg
  intro l hl
  have h : (3:ℝ) ≤ l := by exact_mod_cast (hs l hl).2
  rw [residueWeight_prime (hs l hl).1]
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))

end MersennePrimes
