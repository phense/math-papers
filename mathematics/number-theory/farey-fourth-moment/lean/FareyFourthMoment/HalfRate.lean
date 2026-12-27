-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.FiniteDifference
import Mathlib.Tactic

/-!
# Uniform convergence with every exponent strictly below one half
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set PaperLib.ArithmeticFunction

theorem scale_of_rh (rh : RiemannHypothesis) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      let Q := (N : ℝ)^(1/4 : ℝ)/2
      let L := C*(N : ℝ)^η
      RangeBound N Q L ∧ RangeBound (2*N) Q L := by
  obtain ⟨K,hK,hm⟩ := (ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp rh) η hη
  let A := 1+1/η+K
  have ha : 1 ≤ A := by dsimp [A]; linarith [one_div_pos.mpr hη]
  have hk : K ≤ A := by dsimp [A]; linarith [one_div_pos.mpr hη]
  have hA : 0 < A := by linarith
  refine ⟨A*(2:ℝ)^η, by positivity, ?_⟩
  intro N hN
  let X := (N:ℝ)^(1/4 : ℝ)
  let L := A*2^η*(N:ℝ)^η
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hx : X^4 = N := by
    rw [show X = (N:ℝ)^(1/4 : ℝ) from rfl,← Real.rpow_mul_natCast hp.le]
    norm_num
  have hg : 1 ≤ X/2 := by
    have hu : 0 ≤ X := by unfold X; positivity
    by_contra! h
    have : X^4 < (2:ℝ)^4 := pow_lt_pow_left₀ (by linarith) hu (by decide)
    linarith
  have he : L = A*(↑(2*N : ℕ) : ℝ)^η := by
    unfold L
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hp.le,mul_assoc]
  have hu : (1:ℝ) ≤ (↑(2*N : ℕ) : ℝ)^η :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2*N by omega)) hη.le
  have hl : 1 ≤ L := he.symm ▸ one_le_mul_of_one_le_of_one_le ha hu
  have hs : ∀ n : ℕ, N ≤ n → n ≤ 2*N → RangeBound n (X/2) L := by
    intro n hlo hhi
    have h₁ : (N : ℝ) ≤ n := by exact_mod_cast hlo
    have h₂ : (n : ℝ) ≤ (↑(2*N : ℕ) : ℝ) := by exact_mod_cast hhi
    refine ⟨hg,by linarith,by push_cast at h₂; linarith,hl,?_,?_⟩
    · have hlog := Real.log_le_log (hp.trans_le h₁) h₂
      have hlog' := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) (2*N)) hη
      have h₃ : (1+1/η)*(↑(2*N : ℕ) : ℝ)^η ≤ L := by
        rw [he]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity)
      refine le_trans ?_ h₃
      rw [add_mul,one_mul,one_div,mul_comm η⁻¹,← div_eq_mul_inv]
      exact add_le_add hu (hlog.trans hlog')
    · intro m hmn
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp
      have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
      have hb := hm (m : ℝ) hm₁
      rw [Real.rpow_add (by linarith : (0:ℝ) < m)] at hb
      refine hb.trans ?_
      rw [he,mul_comm ((m:ℝ)^(1/2 : ℝ)),← mul_assoc]
      have h₄ : (m:ℝ) ≤ (↑(2*N : ℕ) : ℝ) := by exact_mod_cast hmn.trans hhi
      gcongr
  exact ⟨hs N le_rfl (by omega),hs (2*N) (by omega) le_rfl⟩

theorem paired_difference_of_rh (rh : RiemannHypothesis) {p : ℝ} (_hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g →
      |mass (2*N) g (Icc 0 1) - mass N g (Icc 0 1)| ≤ K * (N : ℝ)^(-p) := by
  let η := (1/2-p)/3
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨C,hC,h⟩ := scale_of_rh rh hη
  obtain ⟨K,hK,he⟩ := energy_of_rh rh hη
  refine ⟨3640*C^2*(K*(2:ℝ)^η+K), by positivity, ?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 16] with N hn hn'
  intro g hg
  obtain ⟨w,v⟩ := h N hn'
  have hn₁ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine (paired_difference w v hg).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (h₀ (2*N) (by omega)) (h₀ N hn)) (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hn₁.le]
  have hx : ((N : ℝ)^η)^3 / ((N : ℝ)^(1/4 : ℝ))^2 = (N : ℝ)^(-p) := by
    rw [← Real.rpow_mul_natCast hn₁.le,← Real.rpow_mul_natCast hn₁.le,← Real.rpow_sub hn₁]
    congr 1
    unfold η
    push_cast
    ring
  rw [← hx]
  ring

/-- The order threshold and constant are uniform over the bounded Lipschitz unit ball. -/
theorem paired_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g →
      |mass N g (Icc 0 1) - I * ∑' q, pair g q| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,he⟩ := paired_difference_of_rh rh hp hp'
  have hs : (2 : ℝ)^(-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨K/(1-(2:ℝ)^(-p)), div_pos hK (sub_pos.mpr hs), ?_⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1] with N hn hn'
  intro g hg
  exact dyadic_rate hp hK (paired_limit_of_rh rh hg.cont) hn'
    (fun m hm ↦ h₀ m (hn.trans hm) g hg)

theorem paired_circle_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ g : ℝ → ℝ, UnitTest g → g 0 = g 1 →
      |mass N g (Icc 0 1) - 2*I * ∑' q, atom g q| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,h⟩ := paired_rate_of_rh rh hp hp'
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hn
  intro g hg hg'
  have he : (∑' q, pair g q) = 2 * ∑' q, atom g q := by
    rw [← tsum_mul_left]
    exact tsum_congr (pair_circle hg')
  have ht := hn g hg
  rwa [he, ← mul_assoc, mul_comm I 2] at ht

theorem paired_total_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, |totalMass N - C₄| ≤ K * (N : ℝ)^(-p) := by
  obtain ⟨K,hK,h⟩ := paired_rate_of_rh rh hp hp'
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hn
  rw [← paired_total]
  exact hn _ unitTest_const

end FareyFourthMoment
