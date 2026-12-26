module

public import MersennePrimes.JointShare
import Mathlib.Tactic

/-! One uniform logarithmic least-factor estimate at every real endpoint from two onward. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointBad_initial {x Y T : ℝ} (hx : 2 ≤ x) (hY : x ≤ Y) (hT : 1 ≤ T) :
    (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ)*log x ≤
      (log Y/log (3/2))*log T*(⌊x⌋₊.primeCounting:ℝ) := by
  let S := (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)
  have hl := log_pos (by norm_num : (1:ℝ) < 3/2)
  have hx₀ : 0 < x := by linarith
  have hx₁ := log_pos (by linarith : 1 < x)
  have hy := log_pos (by linarith : 1 < Y)
  have ht := log_nonneg hT
  change (S.card:ℝ)*log x ≤ _
  rcases S.eq_empty_or_nonempty with h₀ | ⟨p,hp⟩
  · rw [h₀,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨hs,hu⟩ := mem_filter.mp hp
  have hh := log_le_log (by norm_num) (joint_minFac_lower (Nat.prime_of_mem_primesLE hs) hu)
  have hc : S.card ≤ ⌊x⌋₊.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  have he : log x ≤ log Y/log (3/2)*log T := by
    refine (log_le_log hx₀ hY).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left hh hy.le
  rw [mul_comm (S.card:ℝ)]
  exact mul_le_mul he (Nat.cast_le.mpr hc) (Nat.cast_nonneg _) (by positivity)

theorem jointBad_scale_share (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, 1 ≤ T →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ)*log x ≤
        B*log T*(⌊x⌋₊.primeCounting:ℝ) := by
  obtain ⟨L,hL,h⟩ := jointBad_real hw hi hh hd ht
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 32))
  refine ⟨max (4*L) (log Y/log (3/2)),(by positivity : 0 < 4*L).trans_le
    (le_max_left _ _),?_⟩
  intro x hx T hT
  have hl := log_pos (by linarith : 1 < x)
  have ht' := log_nonneg hT
  rcases le_total Y x with h₁ | h₁
  · obtain ⟨he,hx'⟩ := hY _ h₁
    refine (mul_le_mul_of_nonneg_right (he T hT) hl.le).trans ?_
    calc
      _ = L*log T*(x/log x) := by field_simp
      _ ≤ L*log T*(4*⌊x⌋₊.primeCounting) :=
        mul_le_mul_of_nonneg_left (jointPi_lower hx') (by positivity)
      _ = 4*L*log T*⌊x⌋₊.primeCounting := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht') (Nat.cast_nonneg _)
  exact (jointBad_initial hx h₁ hT).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht') (Nat.cast_nonneg _))

end MersennePrimes
