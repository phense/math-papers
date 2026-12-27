-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Slices
public import FareyFourthMoment.Sharp
import Mathlib.Tactic

/-!
# A uniform bounded Lipschitz estimate

Compare consecutive dyadic orders, keep the same constant for all
normalized tests, and telescope to the already identified weak limit.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set

theorem energy_of_rh (rh : RiemannHypothesis) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, energy N (Icc 0 1) ≤ K * (N : ℝ)^δ := by
  obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp
    (SecondMoment.fareyContL2_isBigO_of_rh rh hd)
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [hK,eventually_ge_atTop 1] with N he hn
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at he
  rw [energy_eq hn,div_le_iff₀ hp]
  refine ((le_abs_self _).trans he).trans ?_
  rw [Real.rpow_add hp,Real.rpow_one,mul_comm (N : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)) hp.le

theorem difference_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g →
      |mass (2*N) g (Icc 0 1) - mass N g (Icc 0 1)| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨b,hb⟩ := fast_of_rh rh (r := (1/3+p)/2) (by linarith) (by linarith)
  have he : 0 < b.r - p := by linarith
  obtain ⟨K,hK,h⟩ := energy_of_rh rh he
  have hc := b.pos
  refine ⟨4000*b.C^2 * (K * (2:ℝ)^(b.r-p) + K), by positivity, ?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 4] with N hn hn'
  intro g hg
  obtain ⟨S,hS,hS'⟩ := wide_pair hn'
  have hn₁ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (b.paired_orders hS hS' hg).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (h₀ (2*N) (by omega)) (h₀ N hn)) (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hn₁.le]
  have hx : (N : ℝ)^(-b.r)*(N : ℝ)^(b.r-p) = (N : ℝ)^(-p) := by
    rw [← Real.rpow_add hn₁,show -b.r + (b.r-p) = -p by ring]
  rw [← hx]
  ring

theorem dyadic_rate {f : ℕ → ℝ} {a p K : ℝ} (hp : 0 < p) (hk : 0 < K)
    (hf : Tendsto f atTop (𝓝 a)) {N : ℕ} (hn : 1 ≤ N)
    (he : ∀ M : ℕ, N ≤ M → |f (2*M) - f M| ≤ K * (M : ℝ)^(-p)) :
    |f N - a| ≤ K / (1 - (2 : ℝ)^(-p)) * (N : ℝ)^(-p) := by
  let B := K / (1 - (2 : ℝ)^(-p))
  have hs : (2 : ℝ)^(-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB : 0 < B := div_pos hk (sub_pos.mpr hs)
  have hstep (m : ℕ) :
      K * (m : ℝ)^(-p) = B * (m : ℝ)^(-p) - B * ((2*m : ℕ) : ℝ)^(-p) := by
    rw [Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
    unfold B
    field_simp [ne_of_gt (sub_pos.mpr hs)]
  have hind (j : ℕ) :
      |f N - f (2^j*N)| ≤ B * (N : ℝ)^(-p) - B * ((2^j*N : ℕ) : ℝ)^(-p) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := he (2^j*N) (le_mul_of_one_le_left (Nat.zero_le N)
        (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)))
      rw [abs_sub_comm, hstep] at hh
      rw [pow_succ', mul_assoc]
      exact (abs_sub_le _ (f (2^j*N)) _).trans ((add_le_add ih hh).trans_eq (by ring))
  have ht : Tendsto (fun j : ℕ ↦ 2^j*N) atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ ↦ 2^j) ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    exact fun j ↦ le_mul_of_one_le_right (Nat.zero_le _) hn
  refine le_of_tendsto ((hf.comp ht).const_sub (f N)).abs ?_
  exact Eventually.of_forall fun j ↦ (hind j).trans (sub_le_self _ (by positivity))

/-- The order threshold and constant are uniform over the bounded Lipschitz unit ball. -/
theorem weak_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g →
      |mass N g (Icc 0 1) - I * ∑' q, pair g q| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,he⟩ := difference_of_rh rh hp hp'
  have hs : (2 : ℝ)^(-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨K/(1-(2:ℝ)^(-p)), div_pos hK (sub_pos.mpr hs), ?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1] with N hn hn'
  intro g hg
  exact dyadic_rate hp hK (paired_limit_of_rh rh hg.cont) hn'
    (fun m hm ↦ h₀ m (hn.trans hm) g hg)

theorem circle_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g → g 0 = g 1 →
      |mass N g (Icc 0 1) - 2*I * ∑' q, atom g q| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,h⟩ := weak_rate_of_rh rh hp hp'
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hn
  intro g hg hg'
  have he : (∑' q, pair g q) = 2 * ∑' q, atom g q := by
    rw [← tsum_mul_left]
    exact tsum_congr (pair_circle hg')
  have ht := hn g hg
  rwa [he, ← mul_assoc, mul_comm I 2] at ht

theorem total_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, |totalMass N - C₄| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,h⟩ := weak_rate_of_rh rh hp hp'
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hn
  rw [← paired_total]
  exact hn _ unitTest_const

end FareyFourthMoment
