module

public import OneSidedSmoothing.Polarization

/-!
# Spatial dilation of a profile and its phase defect
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

def stretch (r : ℝ) (p : ℝ → ℝ) (x : ℝ) := r⁻¹ * p (r⁻¹*x)

variable {r : ℝ} {p : ℝ → ℝ}

theorem stretch_mass (hr : 0 < r) (p : ℝ → ℝ) :
    (∫ x, stretch r p x) = ∫ x, p x := by
  unfold stretch
  rw [integral_const_mul, Measure.integral_comp_mul_left p r⁻¹, inv_inv,
    abs_of_pos hr, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

theorem hat_stretch (hr : 0 < r) (p : ℝ → ℝ) (t : ℝ) :
    hat (stretch r p) t = hat p (r*t) := by
  have he (x : ℝ) : wave t x * (stretch r p x : ℂ) =
      r⁻¹ • (wave (r*t) (r⁻¹*x) * (p (r⁻¹*x) : ℂ)) := by
    have hh : wave (r*t) (r⁻¹*x) = wave t x := by
      unfold wave
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show r*t*(r⁻¹*x) = t*x by
        field_simp]
    rw [hh,stretch,Complex.ofReal_mul,Complex.real_smul]
    ring
  simp only [hat,he]
  rw [integral_smul, Measure.integral_comp_mul_left
    (fun x ↦ wave (r*t) x * (p x : ℂ)) r⁻¹, inv_inv, abs_of_pos hr,inv_smul_smul₀ hr.ne']

theorem action_stretch (hr : 0 < r) (p : ℝ → ℝ) :
    action (stretch r p) = r⁻¹ * action p := by
  simp only [action,hat_stretch hr]
  rw [Measure.integral_comp_mul_left (fun x ↦ energy (hat p x)) r,
    abs_of_pos (inv_pos.mpr hr),smul_eq_mul]

theorem Both.stretch (hp : Both p) (hr : 0 < r) : Both (OneSidedSmoothing.stretch r p) := by
  have hn := inv_ne_zero hr.ne'
  have hi := (integrable_comp_mul_left_iff _ hn).mpr hp.l1
  refine ⟨hi.const_mul _, MemLp.const_mul ((memLp_two_iff_integrable_sq
    hi.aestronglyMeasurable).mpr ?_) _⟩
  exact (integrable_comp_mul_left_iff _ hn).mpr hp.l2.integrable_sq

theorem Window.stretch_off (hp : Window p) (hr : 0 < r) {x : ℝ} (hx : x ∉ Ioo 0 r) :
    stretch r p x = 0 := by
  have hh : r⁻¹*x ∉ Ioo (0 : ℝ) 1 := by
    intro h
    apply hx
    refine ⟨pos_of_mul_pos_right h.1 (inv_pos.mpr hr).le,?_⟩
    simpa using (inv_mul_lt_iff₀ hr).mp h.2
  rw [stretch, hp.off _ hh, mul_zero]

theorem Window.shrink (hp : Window p) (hr : 0 < r) (hr' : r ≤ 1) :
    Window (stretch r p) := by
  refine ⟨hp.toBoth.stretch hr, fun x ↦ mul_nonneg (inv_pos.mpr hr).le (hp.nn _),
    fun x hx ↦ hp.stretch_off hr (fun h ↦ hx ⟨h.1,h.2.trans_le hr'⟩),?_⟩
  rw [stretch_mass hr,hp.mass]

def radial (z w : ℂ) := energy w - energy z - slope z (w-z)

def radialCost (p : ℝ → ℝ) (r : ℝ) := ∫ t, radial (hat p t) (hat p (r*t))

theorem Window.radial_integrable (hp : Window p) (hr : 0 < r) :
    Integrable (fun t ↦ radial (hat p t) (hat p (r*t))) := by
  have hq := hp.toBoth.stretch hr
  have hi := (hq.energy_integrable.sub hp.energy_integrable).sub
    (hp.slope_integrable (hq.sub hp.toBoth))
  change Integrable (fun t ↦ energy (hat (stretch r p) t) - energy (hat p t) -
    slope (hat p t) (hat (stretch r p-p) t)) at hi
  simpa only [radial,hat_sub hq.l1 hp.l1,hat_stretch hr] using hi

theorem Window.radial_eq (hp : Window p) (hr : 0 < r) :
    radialCost p r = (r⁻¹-1)*action p +
      2*π * ∫ x, (level p-potential p x)*stretch r p x := by
  have hq := hp.toBoth.stretch hr
  have hl (x : ℝ) (hx : x ≤ 0) : stretch r p x = 0 :=
    hp.stretch_off hr fun h ↦ hx.not_gt h.1
  have he : radialCost p r =
      ∫ t, energy (hat (stretch r p) t) - energy (hat p t) -
        (slope (hat p t) (hat (stretch r p) t) - slope (hat p t) (hat p t)) := by
    simp only [radialCost, radial,hat_stretch hr,slope,map_sub,mul_sub,Complex.sub_re]
  have hi : Integrable (fun t ↦ energy (hat (stretch r p) t) - energy (hat p t)) :=
    hq.energy_integrable.sub hp.energy_integrable
  have hj : Integrable (fun t ↦ slope (hat p t) (hat (stretch r p) t) -
      slope (hat p t) (hat p t)) :=
    (hp.slope_integrable hq).sub (hp.slope_integrable hp.toBoth)
  rw [he, integral_sub hi hj, integral_sub hq.energy_integrable hp.energy_integrable,
    integral_sub (hp.slope_integrable hq) (hp.slope_integrable hp.toBoth),
    hp.level_eq, hp.pair hq hl]
  simp only [sub_mul, integral_sub (hq.l1.const_mul _) (hp.potential_integrable hq),
    integral_const_mul,stretch_mass hr,hp.mass]
  have hh := action_stretch hr p
  unfold action at *
  linarith

theorem Best.inward (hp : Best p) (hr : 1 < r) :
    radialCost p r⁻¹ = (r-1)*action p := by
  have h := zero_lt_one.trans hr
  have hs := inv_pos.mpr h
  have hq := hp.1.shrink hs (inv_le_one_of_one_le₀ hr.le)
  rw [hp.1.radial_eq hs,inv_inv]
  have he : (∫ x, (level p-potential p x)*stretch r⁻¹ p x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp.contact] with x hx
    by_cases h' : x ∈ Ioo (0 : ℝ) 1
    · simp [hx h']
    · simp [hq.off _ h']
  rw [he,mul_zero,add_zero]

end MathPapers.OneSidedSmoothing
