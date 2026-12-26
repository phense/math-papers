module

public import OneSidedSmoothing.Extremum

/-!
# A lower bound for smooth competitors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogEnergy

variable {p : ℝ → ℝ} {a b c : ℝ}

theorem survival_interval (hp : Window p) (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ᵐ x, x ∈ Ioo a b → c ≤ p x) :
    (b-a)*c ≤ surv (law p) a := by
  rw [hp.survival_formula a ha]
  have hi : IntegrableOn (fun _ ↦ c) (Ioo a b) :=
    integrableOn_const (by simp [volume_Ioo])
  have hl := integral_mono_ae hi (hp.l1.integrableOn (s := Ioo a b))
    ((ae_restrict_iff' measurableSet_Ioo).mpr hc)
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo,max_eq_left (sub_nonneg.mpr hab)] at hl
  exact hl.trans (setIntegral_mono_set hp.l1.integrableOn (ae_of_all _ hp.nn)
    (ae_of_all _ Ioo_subset_Ioi_self))

theorem smooth_lower (hp : Best p) (ha : 0 < a) (ha' : a < 1) :
    (1-a)/70 ≤ smooth p a := by
  have hh := survival_interval hp.1 ha ha'.le (c := 1/70)
    (hp.positive.mono fun _ hx h ↦ hx ⟨ha.trans h.1,h.2⟩)
  rw [smooth,le_div_iff₀ hp.1.first_pos]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr ha'.le) hp.1.first_le]

end LogEnergy

end MathPapers.OneSidedSmoothing
