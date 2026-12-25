module

public import PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! Real averages over the first primes, including functions with fixed finite support. -/

public section
noncomputable section
namespace MersennePrimes
open Filter Finset Topology
open scoped Classical

@[expose] def primeMean (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ q ∈ (Icc 1 n).filter Nat.Prime, f q) /
    (((Icc 1 n).filter Nat.Prime).card:ℝ)
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_sum,mul_div_assoc]

@[expose] def flag (S : Set ℕ) (q : ℕ) : ℝ := if q ∈ S then 1 else 0

theorem flag_bounds (S : Set ℕ) (q : ℕ) : 0 ≤ flag S q ∧ flag S q ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem primeMean_mono {f g : ℕ → ℝ} (n : ℕ) (h : ∀ q : ℕ, q.Prime → f q ≤ g q) :
    primeMean n f ≤ primeMean n g :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun q hq ↦ h q (mem_filter.mp hq).2) (Nat.cast_nonneg _)

theorem primeMean_const (c : ℝ) :
    Tendsto (fun n ↦ primeMean n (fun _ ↦ c)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := PaperLib.Nat.one_le_card_filter_prime_Icc hn
  have h : (0:ℝ) < ((Icc 1 n).filter Nat.Prime).card := Nat.cast_pos.mpr hp
  simp only [primeMean, LinearMap.coe_mk, AddHom.coe_mk, sum_const, nsmul_eq_mul]
  field_simp

theorem primeMean_flag (n : ℕ) (S : Set ℕ) :
    primeMean n (flag S) = (((Icc 1 n).filter (fun q ↦ q ∈ S ∧ q.Prime)).card:ℝ) /
      (((Icc 1 n).filter Nat.Prime).card:ℝ) := by
  simp only [primeMean,LinearMap.coe_mk,AddHom.coe_mk,flag,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,filter_filter,and_comm]

theorem flag_density (S : Set ℕ) (δ : ℝ) :
    PaperLib.Nat.HasRelativePrimeDensity S δ ↔
      Tendsto (fun n ↦ primeMean n (flag S)) atTop (𝓝 δ) := by
  rw [PaperLib.Nat.hasRelativePrimeDensity_def]
  simp_rw [primeMean_flag]

theorem primeMean_sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) {a : ℕ → ℝ}
    (h : ∀ l ∈ s, Tendsto (fun n ↦ primeMean n (f l)) atTop (𝓝 (a l))) :
    Tendsto (fun n ↦ primeMean n (fun q ↦ ∑ l ∈ s, f l q)) atTop (𝓝 (∑ l ∈ s, a l)) := by
  have he : (fun q ↦ ∑ l ∈ s, f l q) = ∑ l ∈ s, f l := by
    ext q
    simp only [Finset.sum_apply]
  simp_rw [he,map_sum]
  exact tendsto_finsetSum _ h

end MersennePrimes
