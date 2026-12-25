module

public import MersennePrimes.RadicalAbelian
public import MersennePrimes.BasisHeight
import Mathlib.Tactic

/-! The discriminant of the radical fields from the two power bases. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField Module

theorem radicalPair_monomial {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) {z a : K} (hz : z^n = 1) (ha : a^r = 2)
    (u : ℕ) {v : ℕ} (hv : v ≤ r) :
    IsIntegral ℤ (z^u * a^v) ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z^u * a^v)‖ ≤ 2 := by
  have iz : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
  have ia : IsIntegral ℤ a := IsIntegral.of_pow hr (by
    rw [ha,← one_add_one_eq_two]
    exact isIntegral_one.add isIntegral_one)
  refine ⟨(iz.pow u).mul (ia.pow v),fun σ ↦ ?_⟩
  have h₁ : ‖σ z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow,← map_pow,hz,map_one,norm_one,one_pow]
  have h₂ : ‖σ a‖^r = 2 := by
    rw [← norm_pow,← map_pow,ha,show σ 2 = 2 by simp [← one_add_one_eq_two]]
    norm_num
  have h₃ : 1 ≤ ‖σ a‖ := by
    by_contra! h
    exact (pow_lt_one₀ (norm_nonneg _) h hr.ne').not_ge (by linarith)
  rw [map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,h₁,one_pow,one_mul]
  exact (pow_le_pow_right₀ h₃ hv).trans_eq h₂

set_option maxHeartbeats 800000 in
theorem radicalPair_discriminant {m t j n : ℕ} {K : Type*} [Field K] [NumberField K]
    (h : radicalChoice m t j) (hn : 0 < n) (hd : m ∣ n) (hk : radicalPair n (t*j) K) :
    Real.log |(NumberField.discr K : ℝ)| + finrank ℚ K ≤ 4 * (finrank ℚ K : ℝ)^2 := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := CyclotomicField n ℚ
  let _ : IsCyclotomicExtension {n} ℚ E := CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨i⟩ := radicalPair_map hk
  let _ : Algebra E K := i.toAlgebra
  obtain ⟨a,ha,ht⟩ := radicalPair_over (E := E) hn hk
  let ζ := IsCyclotomicExtension.zeta n ℚ E
  have hz : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ E
  let b := hz.powerBasis ℚ
  let c := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite E a) ht
  have hc : c.dim = t :=
    c.finrank.symm.trans (radicalPair_abelian (E := E) h hn hd hk).2
  have hr := radicalChoice_pos h
  have htj := Nat.le_of_dvd hr (dvd_mul_right t j)
  have hζ := (hz.map_of_injective (algebraMap E K).injective).pow_eq_one
  have hb (x : Fin b.dim × Fin c.dim) :
      IsIntegral ℤ ((b.basis.smulTower c.basis) x) ∧
        ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ((b.basis.smulTower c.basis) x)‖ ≤ 2 := by
    rw [Basis.smulTower_apply,Algebra.smul_def,b.basis_eq_pow,c.basis_eq_pow,map_pow]
    have h₁ : b.gen = ζ := hz.powerBasis_gen ℚ
    have h₂ : c.gen = a := PowerBasis.ofAdjoinEqTop_gen _ _
    rw [h₁,h₂]
    exact radicalPair_monomial hn hr hζ ha _ (x.2.isLt.le.trans (hc.le.trans htj))
  exact integralBasis_log (b.basis.smulTower c.basis) (fun x ↦ (hb x).1) (fun x ↦ (hb x).2)

end MersennePrimes
