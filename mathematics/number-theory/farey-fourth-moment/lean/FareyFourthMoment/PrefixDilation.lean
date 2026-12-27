-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.MeanWeight
public import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH
public import PaperLib.NumberTheory.LSeries.AnalyticIdentities
public import TauCeti.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# Perron on multiples of a fixed integer

The dilation keeps the coefficients bounded by one on the entire half-line.
Its partial sum and its Dirichlet series both have exact formulas.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory PaperLib.ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def dilation (k n : ℕ) : ℂ := if k ∣ n then (μ (n/k) : ℂ) else 0

def testSum (a : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.Icc 1 N, a k * mertens ((N / k : ℕ) : ℝ)

def reciprocal (z : ℂ) := (z-1)*(riemannZeta₁ z)⁻¹
def factor (y : ℝ) (z : ℂ) := reciprocal z * ((y:ℂ)^z / z)
def integrand (a : ℕ → ℝ) (N : ℕ) (y : ℝ) (z : ℂ) := poly a N z * factor y z

variable {k N : ℕ} {z : ℂ}

theorem dilation_bound (k n : ℕ) : ‖dilation k n‖ ≤ 1 := by
  unfold dilation
  split
  · rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n/k)
  · simp

theorem dilation_sum (hk : 0 < k) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dilation k n = (mertens ((N/k : ℕ) : ℝ) : ℂ) := by
  rw [mertens_natCast,mertensNat,Complex.ofReal_intCast,Int.cast_sum]
  unfold dilation
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun d _ ↦ k*d) (fun n _ ↦ n/k) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hk hl, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hu⟩,
      dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨h,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
    refine Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hk).mpr ?_,Nat.div_le_div_right hu⟩
    rw [one_mul]
    exact Nat.le_of_dvd hl hd
  · exact fun d _ ↦ Nat.mul_div_cancel_left d hk
  · exact fun _ hn ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro d _
    rw [Nat.mul_div_cancel_left _ hk]

theorem dilation_series (hk : 0 < k) (hz : 1 < z.re) :
    LSeries (dilation k) z = (k:ℂ)^(-z) * reciprocal z := by
  have hn : z ≠ 1 := fun hh ↦ by simp [hh] at hz
  have hinj : Function.Injective (fun n : ℕ ↦ k*n) :=
    fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left hk he
  have hs : Function.support (LSeries.term (dilation k) z) ⊆ Set.range (fun n : ℕ ↦ k*n) := by
    intro n h
    by_cases hd : k ∣ n
    · obtain ⟨m,hm⟩ := hd
      exact ⟨m,hm.symm⟩
    · have hne : LSeries.term (dilation k) z n ≠ 0 := h
      simp [LSeries.term_def,dilation,hd] at hne
  rw [reciprocal,← inv_riemannZeta_eq_sub_mul_of_ne_one hn,← LSeries_moebius hz]
  unfold LSeries
  rw [← hinj.tsum_eq hs,← tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [LSeries.term_def]
  rw [LSeries.term_of_ne_zero (Nat.mul_pos hk hd).ne',LSeries.term_of_ne_zero hd.ne',
    dilation,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hk,Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow,Complex.cpow_neg,div_eq_mul_inv,div_eq_mul_inv,
    mul_inv_rev]
  ring

theorem right_term {c : ℝ} (hc : 1 < c) (hk : 0 < k) (y t : ℝ) :
    LSeries (dilation k) (line c t) * TauCeti.perronIntegrand y c t =
      (k:ℂ)^(-line c t) * factor y (line c t) := by
  rw [dilation_series hk (by simpa using hc),TauCeti.perronIntegrand_def,factor,mul_assoc]
  rfl

end FareyFourthMoment.Prefix
