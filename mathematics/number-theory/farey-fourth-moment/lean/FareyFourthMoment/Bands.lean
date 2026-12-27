-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Dilation
public import FareyFourthMoment.Envelope
public import FareyFourthMoment.Summation
import Mathlib.Tactic

/-!
# Möbius blocks in the sawtooth basis

Only frequencies up to N/2^j survive in the difference of two successive cuts.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open PaperLib.ArithmeticFunction FareyFourthMoment.Dyadic MeasureTheory Finset

def coeff (N B k : ℕ) := mertens ((min B (N / k) : ℕ) : ℝ)
def changeCoeff (N j k : ℕ) : ℝ := coeff N (2^(j+1)) k - coeff N (2^j) k
def band (N j : ℕ) (x : ℝ) : ℝ := cut N (2^(j+1)) x - cut N (2^j) x

theorem cut_signal (N B : ℕ) : cut N B = signal N (coeff N B) := funext (cut_swap N B)

theorem cut_integrable (N B p : ℕ) :
    IntegrableOn (fun x ↦ cut N B x ^ p) (Set.Icc (0 : ℝ) 1) := by
  rw [cut_signal]
  exact signal_integrable _ _ _

theorem Envelope.head_L2 (b : Envelope) (N j : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, cut N (2^j) x ^ 2) ≤ 3 * (b.r j * scale j ^ 3)^2 * N := by
  rw [cut_signal]
  refine signal_L2 _ fun k _ ↦ b.bound _ _ ?_
  exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))

theorem band_signal (N j : ℕ) : band N j = signal (N / 2^j) (changeCoeff N j) := by
  funext x
  rw [band, cut_signal, cut_signal, signal, signal, ← sum_sub_distrib, signal]
  simp only [← sub_mul]
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self N (2^j)))
  intro k hk hk'
  have hk1 := (mem_Icc.mp hk).1
  have hp : 0 < 2 ^ j := by positivity
  have hu : N/k ≤ 2^j := by
    by_contra! h
    have he := (Nat.le_div_iff_mul_le hk1).mp h.le
    exact hk' (mem_Icc.mpr ⟨hk1,(Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩)
  have hu' := hu.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j))
  simp [changeCoeff, coeff, min_eq_right hu, min_eq_right hu']

theorem band_integrable (N j p : ℕ) :
    IntegrableOn (fun x ↦ band N j x ^ p) (Set.Icc (0 : ℝ) 1) := by
  rw [band_signal]
  exact signal_integrable _ _ _

theorem Envelope.coeff_bound (b : Envelope) (N j k : ℕ) :
    |changeCoeff N j k| ≤ 2 * (b.r j * scale j ^ 3) := by
  rw [changeCoeff, two_mul]
  refine (abs_sub _ _).trans (add_le_add (b.bound j _ (min_le_left _ _)) (b.bound j _ ?_))
  exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))

private theorem freq_bound (N j : ℕ) :
    ((N / 2^j : ℕ) : ℝ) ≤ (N : ℝ) / scale j ^ 4 := by
  rw [scale_fourth]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using div_nat_le N (2^j) (by positivity)

theorem Envelope.band_sup (b : Envelope) (N j : ℕ) (x : ℝ) :
    |band N j x| ≤ N * b.r j / scale j := by
  have hp := scale_pos j
  have hr := b.nonneg j
  rw [band_signal]
  refine (signal_abs _ (fun k _ ↦ b.coeff_bound N j k) x).trans ?_
  refine (mul_le_mul_of_nonneg_right (freq_bound N j)
    (by positivity : 0 ≤ 2 * (b.r j * scale j ^ 3) / 2)).trans_eq ?_
  field_simp

theorem Envelope.band_L2 (b : Envelope) (N j : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, band N j x ^ 2) ≤ (12 * N) * b.r j ^ 2 * scale j ^ 2 := by
  have hp := scale_pos j
  rw [band_signal]
  refine (signal_L2 _ (fun k _ ↦ b.coeff_bound N j k)).trans ?_
  refine (mul_le_mul_of_nonneg_left (freq_bound N j)
    (by positivity : 0 ≤ 3 * (2 * (b.r j * scale j ^ 3))^2)).trans_eq ?_
  field_simp
  ring

theorem Envelope.bands_fourth (b : Envelope) (N : ℕ) (s : Finset ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (∑ j ∈ s, band N j x)^4) ≤
      192 * A^4 * (N : ℝ)^3 * ∑ j ∈ s, b.r j ^ 4 := by
  refine (sum_fourth s (fun j ↦ band_integrable N j 2) (by positivity : 0 ≤ 12 * (N : ℝ))
    (b.band_L2 N) (b.band_sup N)).trans_eq ?_
  ring

end FareyFourthMoment
