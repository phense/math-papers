module

public import OneSidedSmoothing.ResponseLimit

/-!
# Compactness and admissibility of limiting directions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {M : ℝ} {s : ℕ → Sample p}

theorem extract (hp : Best p)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M) :
    ∃ v, Tangent v ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ t, Tendsto (fun n ↦ hat (s (k n)).signal t) atTop (𝓝 (hat v t)) := by
  have hh (n : ℕ) : squareMass (s n).signal ≤ 50000000000*M := by
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((s n).mass hp (hM n))
  have he : Tendsto (fun n ↦ ∫ x, |(s n).signal x - crop (s n).signal x|) atTop (𝓝 0) := by
    exact squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _))
      (fun n ↦ (s n).exterior hp (hM n)) (tendsto_const_nhds.div_atTop hL)
  obtain ⟨v,hv,_,k,hk,h⟩ := fourier_compact (fun n ↦ (s n).both) hh
    (fun n ↦ (s n).zero hp.1) he
  exact ⟨v,hv,k,hk,h⟩

theorem fatou_pos {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (hf : Measurable f)
    (hi : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hl : ∀ n t, 0 < t → g t ≤ F n t)
    (hu : ∀ᶠ n in atTop, (∫ t in Ioi 0, F n t) ≤ M)
    (ht : ∀ t, 0 < t → Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) ≤ M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  have hd : Tendsto (fun n : ℕ ↦ n+N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n N) tendsto_id
  refine (LogEnergy.fatou_with_poles (s := univ) (F := fun n ↦ F (n+N)) hg hf
    (fun n ↦ hi _) ?_ (fun n ↦ hN _ (Nat.le_add_left _ _)) ?_).2
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact hl _ _ ht'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact ⟨fun _ ↦ (ht _ ht').comp hd,by simp⟩

theorem Sample.bend_bound (s : Sample p) (hp : Best p) :
    IntegrableOn (bend p s.ν s.L) (Ioi 0) ∧
    (∫ t in Ioi 0, bend p s.ν s.L t) ≤ s.L^2 * s.delta := by
  refine ⟨(s.varies.dual hp.1 s.finite).1.const_mul _,?_⟩
  rw [show bend p s.ν s.L = fun t ↦ s.L^2 * defect p s.ν t from rfl,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hp.gap s.varies s.lawAt s.finite) (sq_nonneg _)

theorem direction_limit (hp : Best p) (hv : Tangent v)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M)
    (h : ∀ t, Tendsto (fun n ↦ hat (s n).signal t) atTop (𝓝 (hat v t))) :
    Direction v ∧ Q p v ≤ M := by
  have hh := fatou_pos (F := fun n ↦ bend p (s n).ν (s n).L)
    (integrable_zero ℝ ℝ _) (form_measurable hp.1 hv.toBoth)
    (fun n ↦ ((s n).bend_bound hp).1)
    (fun _ t ht ↦ mul_nonneg (sq_nonneg _) (defect_nonneg _ _ ht))
    (Eventually.of_forall fun n ↦ ((s n).bend_bound hp).2.trans (hM n))
    (fun t ht ↦ bend_limit hp ht hL (h t)
      (Eventually.of_forall fun n ↦ (s n).mode hp.1 ht))
  exact ⟨direction_of_finite hp hv hh.1,hh.2⟩

theorem delta_limit (hp : Best p)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hM : ∀ n, (s n).L^2 * (s n).delta ≤ M) :
    Tendsto (fun n ↦ (s n).delta) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hL
  refine squeeze_zero (fun n ↦ sub_nonneg.mpr (hp.optimal (s n).lawAt (s n).finite))
    (fun n ↦ ?_) ((tendsto_const_nhds (x := M)).div_atTop hh)
  exact (le_div_iff₀' (sq_pos_of_pos (s n).pos)).mpr (hM n)

end Response

end MathPapers.OneSidedSmoothing
