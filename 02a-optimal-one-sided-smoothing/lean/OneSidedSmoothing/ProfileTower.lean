module

public import OneSidedSmoothing.PhaseDerivatives

/-!
# The derivative sequence on the closed interval has exponential growth
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

abbrev Profiles := ℕ → ℝ → ℝ

structure Tower (g : Profiles) (M D : ℝ) : Prop where
  nn : 0 ≤ M
  base : 1 ≤ D
  continuous : ∀ n, Continuous (g n)
  growth : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, |g n x| ≤ M*D^n
  primitive : ∀ n, ∀ x ∈ Icc (0:ℝ) 1,
    g n x = g n 0 + ∫ y in (0:ℝ)..x, g (n+1) y

variable {p : ℝ → ℝ} {a M D : ℝ} {u : Frames} {g : Profiles}

theorem Orbit.tower (hu : Orbit p u) (hp : Best p) (ha : 24 ≤ a)
    (hd : ∀ t, |t| * ‖hat p t‖ ≤ a) : Tower (chart u) (3*seed a) (rate a) := by
  have hc := hu.stable hp
  refine ⟨by unfold seed; positivity,rate_one (by linarith),
    fun _ ↦ anchor_continuous _ (hc.cells _),fun n _ h ↦ hu.bounds hp ha hd n h,?_⟩
  intro n x hx
  have he := anchor_primitive (hc.cells (n+1)) (hc.cells _) (hc.contact _) (hc.read _)
    (hc.two _) (hc.grid _) (hu.follows hp (n+1)).residue_step hx
  unfold chart
  rw [← he]
  simp [anchor]

theorem Orbit.trace (hu : Orbit p u) (hp : Best p) :
    EqOn (chart u 0) (traceProfile p) (Icc (0:ℝ) 1) := by
  have hc : Continuous (chart u 0) := anchor_continuous _ ((hu.stable hp).cells _)
  have he : chart u 0 =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] traceProfile p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (hu.chart_ae hp 0),
      ae_restrict_of_ae hp.canonical] with t ht h₁ h₂
    rw [← h₁ ht,hu.init]
    rw [indicator_of_mem ht] at h₂
    exact h₂
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
  exact Measure.eqOn_of_ae_eq he hc.continuousOn hp.1.profile_continuous.continuousOn
    (by rw [interior_Icc,closure_Ioo zero_ne_one])

theorem profile_tower (hp : Best p) :
    ∃ (g : Profiles) (M D : ℝ), Tower g M D ∧ EqOn (g 0) (traceProfile p) (Icc (0:ℝ) 1) := by
  obtain ⟨C,hC,hd⟩ := fourier_decay hp
  obtain ⟨u,hu⟩ := exists_orbit p
  exact ⟨chart u,_,_,hu.tower hp (a := 24+C) (by linarith)
    (fun t ↦ by linarith only [hd t]),hu.trace hp⟩

def integrated (g : Profiles) : Profiles
  | 0 => fun x ↦ ∫ y in (0:ℝ)..x, g 0 y
  | n+1 => g n

theorem Tower.integrate (h : Tower g M D) : Tower (integrated g) M D := by
  refine ⟨h.nn,h.base,?_,?_,?_⟩
  · rintro (_|n)
    · exact intervalIntegral.continuous_primitive (h.continuous 0).intervalIntegrable _
    exact h.continuous n
  · rintro (_|n) x hx
    · rw [integrated,pow_zero,mul_one]
      calc
        _ ≤ ∫ t in (0:ℝ)..x, |g 0 t| := intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ _ in (0:ℝ)..x, M := intervalIntegral.integral_mono_on hx.1
          ((h.continuous 0).abs.intervalIntegrable _ _) intervalIntegrable_const
          fun t ht ↦ by simpa using h.growth 0 t ⟨ht.1,ht.2.trans hx.2⟩
        _ ≤ _ := by
          rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
          exact mul_le_of_le_one_left h.nn hx.2
    exact (h.growth n x hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.base (Nat.le_succ n)) h.nn)
  · rintro (_|n) x hx
    · simp [integrated]
    exact h.primitive n x hx

end Entire

end MathPapers.OneSidedSmoothing
