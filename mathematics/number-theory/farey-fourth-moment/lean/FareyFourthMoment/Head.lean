-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Remainder
public import FareyFourthMoment.Geometry
import Mathlib.Tactic

/-!
# A fixed cut on the complement of the rational cells

Only the head uses an almost-everywhere reflection. Rational evaluation points
remain covered by the pointwise theorem under RH.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory Finset
open scoped ArithmeticFunction.Moebius

private def Regular (x : ℝ) : Prop := ∀ n : ℕ, 0 < n → Int.fract (n*x) ≠ 0

private theorem ae_regular : ∀ᵐ x : ℝ, Regular x := by
  filter_upwards [(Set.countable_range (fun p : ℤ × ℕ ↦ (p.1 : ℝ) / p.2)).ae_notMem volume]
    with x hx
  intro n hn he
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp he
  apply hx
  refine ⟨(z,n),?_⟩
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  change (z : ℝ)/n = x
  rw [hz, mul_div_cancel_left₀ _ hp.ne']

private theorem rotation_flip {x : ℝ} (hx : Regular x) (m : ℕ) :
    rotation m (1-x) = -rotation m x := by
  rw [rotation, rotation, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [show (k : ℝ) * (1-x) = -(k*x) + k by ring, saw_period, saw, saw,
    Int.fract_neg (hx _ (mem_Icc.mp hk).1)]
  ring

theorem rotation_abs (m : ℕ) (x : ℝ) : |rotation m x| ≤ (m : ℝ) / 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 m, (1/2 : ℝ) := sum_le_sum fun _ _ ↦ abs_saw _
    _ = _ := by simp; ring

private theorem head_side {N m a q : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    (hq : 0 < q) (ha : Nat.Coprime a q) (hqH : (q : ℝ) ≤ N / H N) (hl : H N < q)
    {x y : ℝ} (he : (q : ℝ) * x = a + y) (hy : 0 ≤ y) (hny : y ≤ H N / N) :
    |rotation m x| ≤ 4 * (N / H N) := by
  have hp := H_pos hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hu : |rotation m y / q| ≤ N / H N := by
    rw [abs_div, abs_of_pos hqr]
    have hv : |rotation m y| ≤ (N : ℝ) := (rotation_abs m y).trans (by linarith)
    gcongr
  have hv : (m : ℝ)*y ≤ N/H N := by
    calc
      _ ≤ (N : ℝ) * (H N/N) := by gcongr
      _ = H N := mul_div_cancel₀ _ hn.ne'
      _ ≤ _ := (le_div_iff₀ hp).mpr (by nlinarith [H_sq_le hN])
  have ht := abs_sub_le (rotation m x) (rotation m y / q) (0 : ℝ)
  simp only [sub_zero] at ht
  exact ht.trans ((add_le_add (rotation_transfer m hq ha he hy) hu).trans (by linarith))

private theorem head_rotation {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) {x : ℝ}
    (hx : x ∈ rest N) (hr : Regular x) : |rotation m x| ≤ 4 * (N / H N) := by
  obtain ⟨a,q,hq,ha,hc,hu,he⟩ := dirichlet_window (H_ge hN) (H_le hN) hx.1
  have hl : H N < q := by
    by_contra! h
    have hz := (rest_away hN hx a q hq ha hc h).resolve_right (not_le.mpr he)
    exact hr q hq (by rw [hz, Int.fract_natCast])
  rcases le_total (a : ℝ) (q * x) with h | h
  · exact head_side hN hm hq hc hu hl
      (show (q : ℝ) * x = a + |(q : ℝ)*x-a| by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring)
      (abs_nonneg _) he.le
  · have hs := head_side hN hm hq ((Nat.coprime_self_sub_left ha).mpr hc) hu hl
      (show (q : ℝ) * (1-x) = ((q-a : ℕ) : ℝ) + |(q : ℝ)*x-a| by
        rw [Nat.cast_sub ha, abs_of_nonpos (sub_nonpos.mpr h)]; ring) (abs_nonneg _) he.le
    rwa [rotation_flip hr, abs_neg] at hs

theorem head_sup {N : ℕ} (hn : 1 ≤ N) (B : ℕ) :
    ∀ᵐ x ∂volume.restrict (rest N), |cut N B x| ≤ B * (4 * (N/H N)) := by
  filter_upwards [ae_restrict_mem (measurable_rest N),ae_restrict_of_ae ae_regular] with x hx hr
  unfold cut
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 B, 4 * (N/H N) := by
      refine sum_le_sum fun d _ ↦ ?_
      have hc : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans
        (head_rotation hn (Nat.div_le_self N d) hx hr)
    _ = _ := by simp

end FareyFourthMoment
