module

public import OneSidedSmoothing.RationalTests

/-!
# Compactness of the Fourier transforms of tight half-line variations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime (wave_lipschitz)

variable {v : ℝ → ℝ} {M : ℝ}

theorem crop_lipschitz (hv : MemLp v 2) (hm : squareMass v ≤ M) (s t : ℝ) :
    dist (hat (crop v) s) (hat (crop v) t) ≤ |s-t| * √M := by
  have hc := crop_both hv
  have hl : (∫ x, |crop v x|) ≤ √M := by
    refine le_sqrt_of_sq_le ?_
    exact (hc.mass_of_support (crop_off _)).trans ((crop_mass hv).trans hm)
  have hi (r : ℝ) : Integrable (fun x ↦ wave r x * (crop v x:ℂ)) :=
    integrable_wave_mul hc.l1.ofReal _
  rw [dist_eq_norm,hat,hat,← integral_sub (hi s) (hi t)]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  rw [← integral_const_mul]
  exact integral_mono ((hi s).sub (hi t)).norm (hc.l1.abs.const_mul _) (fun x ↦ by
      rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      by_cases hx : x ∈ Ioo (0:ℝ) 1
      · have hh : |x| ≤ 1 := by rw [abs_of_pos hx.1];exact hx.2.le
        exact mul_le_mul_of_nonneg_right ((wave_lipschitz s t x).trans
          (mul_le_of_le_one_right (abs_nonneg _) hh)) (abs_nonneg _)
      · simp [crop_off _ _ hx])

theorem extend_tests {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hF : ∀ n s t, dist (F n s) (F n t) ≤ |s-t| * C)
    (hf : ∀ s t, dist (f s) (f t) ≤ |s-t| * C)
    (h : ∀ q : ℚ, Tendsto (fun n ↦ F n q) atTop (𝓝 (f q))) (t : ℝ) :
    Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_dist_lt t (by positivity : 0 < ε/(4*(C+1)))
  rw [Real.dist_eq,lt_div_iff₀ (by positivity : 0 < 4*(C+1))] at hq
  filter_upwards [Metric.tendsto_nhds.mp (h q) (ε/2) (half_pos he)] with n hn
  have hh := dist_triangle (F n t) (F n q) (f t)
  have hh' := dist_triangle (F n q) (f q) (f t)
  have ht := hf q t
  rw [abs_sub_comm] at ht
  linarith only [hn,hh,hh',hF n t q,ht,hq,abs_nonneg (t-(q:ℝ))]

theorem fourier_compact {u : ℕ → ℝ → ℝ} (hu : ∀ n, Both (u n))
    (hM : ∀ n, squareMass (u n) ≤ M) (hz : ∀ n, (∫ x, u n x) = 0)
    (ht : Tendsto (fun n ↦ ∫ x, |u n x - crop (u n) x|) atTop (𝓝 0)) :
    ∃ v : ℝ → ℝ, Tangent v ∧ squareMass v ≤ M ∧ ∃ k : ℕ → ℕ,
      StrictMono k ∧ ∀ t, Tendsto (fun n ↦ hat (u (k n)) t) atTop (𝓝 (hat v t)) := by
  obtain ⟨v,hv,hm,k,hk,h⟩ := crop_subseq (fun n ↦ (hu n).l2) hM
  have hh (t : ℝ) : Tendsto (fun n ↦ hat (crop (u (k n))) t) atTop (𝓝 (hat (crop v) t)) :=
    extend_tests (sqrt_nonneg M) (fun n ↦ crop_lipschitz (hu (k n)).l2 (hM _))
      (crop_lipschitz hv hm) h t
  have he (t : ℝ) : Tendsto (fun n ↦ hat (u (k n)) t) atTop (𝓝 (hat (crop v) t)) := by
    have hl : Tendsto (fun n ↦ hat (u (k n)) t - hat (crop (u (k n))) t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (ht.comp hk.tendsto_atTop)
      rw [← hat_sub (hu _).l1 (crop_both (hu _).l2).l1]
      exact hat_bound _ _
    simpa only [sub_add_cancel,zero_add] using hl.add (hh t)
  refine ⟨crop v,⟨crop_both hv,crop_off _,?_⟩,(crop_mass hv).trans hm,k,hk,he⟩
  have hl := he 0
  simp only [hat_zero,hz,Complex.ofReal_zero] at hl
  have hh' := tendsto_nhds_unique hl tendsto_const_nhds
  exact_mod_cast hh'

end Response

end MathPapers.OneSidedSmoothing
