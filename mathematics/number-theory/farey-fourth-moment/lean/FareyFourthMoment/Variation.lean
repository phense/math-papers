-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.RootExcess
public import FareyFourthMoment.HalfRate
public import FareyFourthMoment.ProfileTail
import Mathlib.Tactic

/-!
# Total variation before the cells collapse

Use the true second moment to control the excess. The total mass estimate
supplies the opposite inequality and pays for the omitted profile tail.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Set

def variationError (N : ℕ) (S : ℝ) :=
  (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, |U N x ^ 4 - spread N S x|

theorem variation_nonneg (N : ℕ) (S : ℝ) : 0 ≤ variationError N S :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)

private theorem fourth_integrable (N : ℕ) :
    IntegrableOn (fun x ↦ U N x ^ 4) (Icc 0 1) := by
  simpa only [one_mul] using weighted_integrable N (g := fun _ ↦ 1) continuousOn_const

theorem variation_of_excess {N : ℕ} {S A : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |U N x ^ 4 - spread N S x| +
      (U N x ^ 4 - spread N S x) ≤ A*U N x ^ 2) :
    variationError N S + (C₄ - spreadMass N S) ≤
      A*energy N (Icc 0 1) + |totalMass N - C₄| := by
  have hu := fourth_integrable N
  have hv := spread_integrable N S
  have he := setIntegral_mono_on ((hu.sub hv).abs.add (hu.sub hv))
    ((square_integrable N).const_mul A) measurableSet_Icc h
  rw [integral_add' (hu.sub hv).abs (hu.sub hv),integral_sub' hu hv,integral_const_mul] at he
  simp only [Pi.sub_apply] at he
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)
  have hl := neg_le_abs (totalMass N - C₄)
  simp only [totalMass,mass_scaled,one_mul] at hl ⊢
  unfold variationError spreadMass energy
  linarith only [hh,hl]

theorem Fast.variation {N : ℕ} {S : ℝ} (b : Fast) (w : Wide N S) :
    variationError N S + (C₄ - spreadMass N S) ≤
      6000*b.C^2*(N : ℝ)^(-b.r)*energy N (Icc 0 1) + |totalMass N - C₄| := by
  exact variation_of_excess fun _ hx ↦ b.excess w hx

/-- Joint bound for variation and missing mass, uniform in the window size. -/
theorem variation_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S →
      variationError N S + (C₄ - spreadMass N S) ≤ C * (N : ℝ)^(-p) := by
  obtain ⟨b,hb⟩ := fast_of_rh rh (r := (1/3+p)/2) (by linarith) (by linarith)
  obtain ⟨K,hK,he⟩ := energy_of_rh rh (show 0 < b.r-p by linarith)
  obtain ⟨L,hL,ht⟩ := paired_total_rate_of_rh rh hp (by linarith)
  have hc := b.pos
  refine ⟨6000*b.C^2*K+L, by positivity, ?_⟩
  filter_upwards [he,ht] with N hN hT
  intro S w
  have hn : (0 : ℝ) < N := by exact_mod_cast w.frame.hn
  refine (b.variation w).trans ((add_le_add (mul_le_mul_of_nonneg_left hN
    (by positivity)) hT).trans_eq ?_)
  have hx : (N : ℝ)^(-b.r)*(N : ℝ)^(b.r-p) = (N : ℝ)^(-p) := by
    rw [← Real.rpow_add hn,show -b.r + (b.r-p) = -p by ring]
  rw [← hx]
  ring

/-- Taking the square root of the prefix bound saves half a power in the
comparison with the moving density, up to arbitrary positive losses. -/
theorem root_variation_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S →
      variationError N S + (C₄ - spreadMass N S) ≤ C * (N : ℝ)^(-p) := by
  let ε := (1/2-p)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨b⟩ := Prefix.transform_of_rh rh he
  obtain ⟨v,_⟩ := fast_of_rh rh (r := 1/4) (by norm_num) (by norm_num)
  obtain ⟨K,hK,he'⟩ := energy_of_rh rh he
  obtain ⟨L,hL,ht⟩ := paired_total_rate_of_rh rh hp hp'
  have hc := b.globalCost_pos v
  refine ⟨4*b.globalCost v*K+L, by positivity, ?_⟩
  filter_upwards [he',ht] with N hN hT
  intro S w
  have hn : (0 : ℝ) < N := by exact_mod_cast w.frame.hn
  have hv := variation_of_excess (N := N) (S := S) (fun _ hx ↦ b.excess v w hx)
  refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hN (by positivity)) hT).trans_eq ?_)
  have hx : (N : ℝ)^(-(1/2)+2*ε)*(N : ℝ)^ε = (N : ℝ)^(-p) := by
    rw [← Real.rpow_add hn,show -(1/2)+2*ε+ε = -p by unfold ε; ring]
  rw [← hx]
  ring

theorem spread_test (N : ℕ) (S : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) :
    |mass N g (Icc 0 1) - (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, g x * spread N S x| ≤
      variationError N S := by
  have hh := ae_restrict_of_forall_mem measurableSet_Icc
    (μ := volume) (s := Icc (0 : ℝ) 1) (fun x hx ↦ show ‖g x‖ ≤ 1 by
      simpa only [Real.norm_eq_abs] using hb x hx)
  have hu := fourth_integrable N
  have hv := spread_integrable N S
  have h₁ := hu.bdd_mul hg.aestronglyMeasurable hh
  have h₂ := hv.bdd_mul hg.aestronglyMeasurable hh
  rw [mass_scaled, ← mul_sub, abs_mul, Nat.abs_cast, ← integral_sub h₁ h₂,variationError]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (Nat.cast_nonneg _)
  refine setIntegral_mono_on (h₁.sub h₂).abs (hu.sub hv).abs measurableSet_Icc ?_
  intro x hx
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb x hx)

/-- The test may vary with N and S and cut across the interior of any peak. -/
theorem measurable_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ S : ℝ, Wide N S → ∀ g : ℝ → ℝ, Measurable g →
      (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 1) →
      |mass N g (Icc 0 1) - (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, g x * spread N S x| ≤
        C * (N : ℝ)^(-p) := by
  obtain ⟨C,hC,h⟩ := root_variation_of_rh rh hp hp'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hn
  intro S w g hg hb
  exact (spread_test N S hg hb).trans ((le_add_of_nonneg_right
    (sub_nonneg.mpr (w.frame.spread_le (profile_integrable_of_rh rh)))).trans (hn S w))

/-- The order on the auxiliary interval is chosen from the tail threshold. -/
theorem integral_tail_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      (∫ u in Ioi t, F u ^ 4) ≤ C * t^(-(2*p)) := by
  obtain ⟨K,hK,h⟩ := root_variation_of_rh rh hp hp'
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  have hi := profile_integrable_of_rh rh
  have hI := profile_pos_of_rh rh
  refine ⟨max K (I * ((n₀:ℝ)+1)^(2*p)), hK.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  have ht0 := zero_lt_one.trans_le ht
  by_cases hn : (n₀:ℝ) ≤ t
  · let n := ⌈4*t^2⌉₊
    have hl : 4*t^2 ≤ (n:ℝ) := Nat.le_ceil _
    have hu : (n:ℝ) < 4*t^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have htn : t^2 ≤ (n:ℝ) := by nlinarith
    have hnn : n₀ ≤ n := by exact_mod_cast (show (n₀:ℝ) ≤ n by nlinarith)
    have w : Wide n t := ⟨ht,hl,by nlinarith⟩
    have he := h₀ n hnn t w
    have ha : 0 ≤ ∫ u in Ioi t, F u ^ 4 := integral_nonneg fun _ ↦ fourth_nonneg _
    have hb : (∫ u in Ioi t, F u ^ 4) ≤ K * (n:ℝ)^(-p) := by
      linarith only [he,ha,w.frame.spread_deficit hi,variation_nonneg n t]
    refine hb.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      (hK.trans_le (le_max_left _ _)).le)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) htn (neg_nonpos.mpr hp.le)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  · have hh : (∫ u in Ioi t, F u ^ 4) ≤ I := by
      have ha := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht0.le))
      rw [intervalIntegral.integral_of_le ht0.le] at ha
      exact (le_add_of_nonneg_left (integral_nonneg (fun _ ↦ fourth_nonneg _))).trans_eq ha
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul hh (Real.rpow_le_rpow ht0.le (by linarith : t ≤ (n₀:ℝ)+1)
      (by positivity : 0 ≤ 2*p)) (by positivity) hI.le).trans (le_max_right _ _)

/-- Relative error with any saving below one in the original window size. -/
theorem refined_relative_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i ∈ windows N,
      |(i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) - I| ≤ C * H N ^ (-(2*p)) := by
  obtain ⟨K,hk,ht⟩ := integral_tail_of_rh rh hp hp'
  obtain ⟨b⟩ := control_of_rh rh
  have hc := b.pos
  refine ⟨92*b.C*(27*b.C)^3+K, by positivity, ?_⟩
  intro N hn i hi
  have hg := H_ge hn
  have h := H_pos hn
  rw [add_mul]
  refine (abs_sub_le _ (∫ t in (0 : ℝ)..H N, F t ^ 4) _).trans (add_le_add ?_ ?_)
  · refine (b.localization.relative_error hn hi).trans ?_
    change 92*b.C*(27*b.C)^3 * (1/H N ^ 2) ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_le hg (by push_cast; linarith)
  · have hs : (∫ t in (0 : ℝ)..H N, F t ^ 4) + (∫ t in Ioi (H N), F t ^ 4) = I :=
      intervalIntegral.integral_interval_add_Ioi b.integrable
        (b.integrable.mono_set (Ioi_subset_Ioi h.le))
    rw [← hs, sub_add_cancel_left, abs_neg, abs_of_nonneg (integral_nonneg (fun _ ↦ by positivity))]
    exact ht _ hg

end FareyFourthMoment
