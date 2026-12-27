-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Primitive
public import FareyFourthMoment.Decay
public import FareyFourthMoment.Relative
import Mathlib.Tactic

/-!
# A sharper tail for the one-sided Farey profile

Keep the cutoff fixed while the order tends to infinity. The weighted
rotation bound then costs B/t and the centered constant disappears.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory PaperLib.ArithmeticFunction Set

/-- Transferring a finite cutoff to the limiting profile requires no derivative
or interchange of the profile integral and a conditional series. -/
theorem profile_cut {α C : ℝ} (hp : 0 < α) (ha : α ≤ 1) (hc : 0 ≤ C)
    (hm : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (1-α))
    {B : ℕ} (hB : 1 ≤ B) {t : ℝ} (ht : 0 < t) :
    |F t| ≤ (B : ℝ)/t + C/α * (B : ℝ)^(-α) := by
  let c := t^2*(1+Real.log B)+t/2
  have hh : Tendsto (fun n : ℕ ↦ (B : ℝ) + t*(C/α * (B : ℝ)^(-α)) + c/n)
      atTop (𝓝 ((B : ℝ) + t*(C/α * (B : ℝ)^(-α)))) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat c).const_add
      ((B : ℝ) + t*(C/α * (B : ℝ)^(-α)))
  rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ _ ht.ne']
  refine le_of_tendsto_of_tendsto ((profile_limit ht.le).abs.const_mul t) hh ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)] with n hn htn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : t/n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hnp).mpr htn⟩
  have h₁ := mul_le_mul_of_nonneg_left (power_tail hp ha hc hm hn hB hy) hy.1
  rw [← abs_of_nonneg hy.1, ← abs_mul, abs_of_nonneg hy.1,
    show t/n * (C/α * n * (B : ℝ)^(-α)) = t*(C/α * (B : ℝ)^(-α)) by field_simp] at h₁
  have h₂ := weighted_cut n B hy
  rw [show (n : ℝ)*(t/n)^2*(1+Real.log B) = t^2*(1+Real.log B)/n by field_simp] at h₂
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht, U, ← mul_div_assoc, mul_div_right_comm]
  unfold c
  rw [add_div,div_right_comm t 2 (n : ℝ)]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,hy.1]

theorem Fast.profile_decay (b : Fast) {t : ℝ} (ht : 1 ≤ t) :
    |F t| ≤ 6*b.C*t^(-b.r) := by
  let B := ⌈t^(2/3 : ℝ)⌉₊
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hb : t^(2/3 : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
  have hx : 1 ≤ t^(2/3 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hB : 1 ≤ B := by exact_mod_cast hx.trans hb
  have hu : (B : ℝ) ≤ 2*t^(2/3 : ℝ) := by
    linarith [show (B : ℝ) < t^(2/3 : ℝ) + 1 from Nat.ceil_lt_add_one (by positivity)]
  have he : (B : ℝ)/t ≤ 2*t^(-b.r) := by
    refine (div_le_div_of_nonneg_right hu ht0.le).trans ?_
    rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
      (by linarith [b.hi])) (by norm_num)
  have ha : 1/4 ≤ 3*b.r/2 := by linarith [b.lo]
  have hpos : 0 < 3*b.r/2 := by linarith
  have hs : (B : ℝ)^(-(3*b.r/2)) ≤ t^(-b.r) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hpos.le)).trans_eq ?_
    rw [← Real.rpow_mul ht0.le, show (2/3 : ℝ)*(-(3*b.r/2)) = -b.r by ring]
  have hc : b.C/(3*b.r/2) ≤ 4*b.C := by
    rw [div_le_iff₀ hpos]
    nlinarith [b.ge]
  have hcp := b.pos
  refine (profile_cut hpos (by linarith [b.hi]) hcp.le b.bound hB ht0).trans ?_
  refine (add_le_add he (mul_le_mul hc hs (by positivity) (by positivity))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [b.ge]) (by positivity)

/-- A common power bound for the height and the remaining fourth mass. -/
theorem profile_and_tail_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      |F t| + (∫ u in Ioi t, F u ^ 4) ≤ C * t^(-p) := by
  obtain ⟨b,hr⟩ := fast_of_rh rh (r := (1+p)/4) (by linarith) (by linarith)
  have hc := b.pos
  refine ⟨6*b.C + (6*b.C)^4/p, by positivity, ?_⟩
  intro t ht
  have ht0 := zero_lt_one.trans_le ht
  have ha : -(1+p) < -1 := by linarith
  rw [add_mul]
  refine add_le_add ((b.profile_decay ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity))) ?_
  have hi := (profile_integrable_of_rh rh).mono_set (Ioi_subset_Ioi ht0.le)
  calc
    _ ≤ ∫ u in Ioi t, (6*b.C)^4 * u^(-(1+p)) := by
      refine setIntegral_mono_on hi ((integrableOn_Ioi_rpow_of_lt ha ht0).const_mul _)
        measurableSet_Ioi ?_
      intro u hu
      have hu' := ht.trans (le_of_lt hu)
      have hh := pow_le_pow_left₀ (abs_nonneg _) (b.profile_decay hu') 4
      rwa [← abs_pow, abs_of_nonneg (fourth_nonneg _), mul_pow,
        ← Real.rpow_mul_natCast (zero_le_one.trans hu'),
        show -b.r * (4 : ℕ) = -(1+p) by push_cast; linarith] at hh
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt ha ht0,
        show -(1+p) + 1 = -p by ring]
      ring

/-- The order-independent constant controls every admissible oriented cell. -/
theorem relative_rate_of_rh (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i ∈ windows N,
      |(i.1 : ℝ)^5 * mass N (fun _ ↦ 1) (cell N i) - I| ≤ C * H N ^ (-p) := by
  obtain ⟨K,hk,ht⟩ := profile_and_tail_of_rh rh hp hp'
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
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (ht _ hg)

end FareyFourthMoment
