module

public import OneSidedSmoothing.SingularForcing

/-!
# Behavior of the first logarithmic variation under concentration
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p f g : ℝ → ℝ} {a d : ℝ}

theorem square_cauchy (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, f x * g x)^2 ≤ squareMass f * squareMass g := by
  let k := ∫ x, f x * g x
  have hh (a : ℝ) : (2*k)*a ≤ squareMass f+a^2*squareMass g := by
    have hu : Integrable (fun x ↦ f x * g x) := hf.integrable_mul hg
    have he := integral_mono (hu.const_mul (2*a))
      (hf.integrable_sq.add (hg.integrable_sq.const_mul (a^2)))
      (fun x ↦ show 2*a*(f x*g x) ≤ f x^2+a^2*g x^2 from
        by linarith only [sq_nonneg (f x-a*g x)])
    rw [integral_add' hf.integrable_sq (hg.integrable_sq.const_mul _),
      integral_const_mul,integral_const_mul] at he
    unfold squareMass k
    linarith only [he]
  change k^2 ≤ _
  rcases (squareMass_nonneg g).eq_or_lt with he|he
  · have hn : g =ᵐ[volume] 0 := by
      have hh' := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x))
        hg.integrable_sq).mp he.symm
      exact hh'.mono (fun _ hx ↦ sq_eq_zero_iff.mp hx)
    have hz : k = 0 := by
      unfold k
      refine Eq.trans (integral_congr_ae (g := fun _ ↦ (0:ℝ)) ?_) (integral_zero _ _)
      filter_upwards [hn] with x hx
      simp only [hx,Pi.zero_apply,mul_zero]
    simp [hz,← he]
  · have hl := hh (k/squareMass g)
    field_simp at hl
    linarith only [hl]

theorem Direction.compress (hv : Direction v) (hd : 0 < d) (hd' : d ≤ 1) :
    Direction (stretch d v) := by
  refine ⟨⟨hv.toBoth.stretch hd,?_,by rw [stretch_mass hd,hv.zero]⟩,?_⟩
  · intro x hx
    rw [stretch,hv.off,mul_zero]
    intro h
    apply hx
    refine ⟨pos_of_mul_pos_right h.1 (inv_pos.mpr hd).le,?_⟩
    exact lt_of_lt_of_le (by simpa using (inv_mul_lt_iff₀ hd).mp h.2 : x < d) hd'
  · have hi := (integrable_comp_mul_left_iff _ hd.ne').mpr hv.jet
    refine (hi.const_mul (d⁻¹^2)).congr (ae_of_all _ fun t ↦ ?_)
    change d⁻¹^2*jetWeight v (d*t) = _
    unfold jetWeight
    rw [hat_stretch hd]
    field_simp

theorem area_compress (v : ℝ → ℝ) (hd : 0 < d) :
    d*sineArea (stretch d v) = sineArea v := by
  simp only [sineArea,hat_stretch hd]
  rw [integral_comp_mul_left_Ioi (fun t ↦ (hat v t).im) 0 hd,mul_zero,
    smul_eq_mul,mul_inv_cancel_left₀ hd.ne']

theorem mass_compress (v : ℝ → ℝ) (hd : 0 < d) :
    d*squareMass (stretch d v) = squareMass v := by
  simp only [squareMass,stretch,mul_pow,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun x ↦ v x ^ 2) d⁻¹,inv_inv,abs_of_pos hd,smul_eq_mul]
  field_simp

theorem weak_compress (hf : MemLp f 2) (hv : Both v) :
    Tendsto (fun d ↦ d * ∫ x, f x * stretch d v x) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := ((hz.mul_const (squareMass f)).mul_const (squareMass v)).sqrt
  rw [zero_mul,zero_mul,Real.sqrt_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht)
  filter_upwards [small_cells] with d hd
  rw [sub_zero,Real.norm_eq_abs]
  have h := hd.1
  have h₀ := squareMass_nonneg f
  have h₁ := squareMass_nonneg v
  refine (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr ?_
  rw [sq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left (square_cauchy hf (hv.stretch h).l2) (sq_nonneg _)).trans_eq ?_
  rw [← mass_compress v h]
  ring

theorem singular_limit (hp : Best p) (hv : Direction v) :
    Tendsto (fun d ↦ d * ell p (stretch d v)) (𝓝[>] 0) (𝓝 (-π/2*sineArea v)) := by
  obtain ⟨f,hf,he⟩ := singular_forcing hp
  have hh := (weak_compress hf hv.toBoth).sub_const (π/2*sineArea v)
  rw [zero_sub,← neg_mul,← neg_div] at hh
  refine hh.congr' ?_
  filter_upwards [small_cells] with d hd
  rw [← he (hv.compress hd.1 (by linarith [hd.2])),mul_add,
    mul_left_comm d (π/2),area_compress v hd.1,add_sub_cancel_right]

end Response

end MathPapers.OneSidedSmoothing
