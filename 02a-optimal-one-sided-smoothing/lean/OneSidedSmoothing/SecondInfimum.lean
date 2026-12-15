module

public import OneSidedSmoothing.SecondPrime

/-!
# Comparison principles for the next coefficients of both infima
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b c s ε : ℝ}

theorem scaled_infimum {S : ℝ → Set ℝ}
    (hl : ∀ᶠ u in atTop, ∀ y ∈ S u, a ≤ u*(y-secondMain u))
    (hh : ∀ᶠ u in atTop, ∃ y ∈ S u, u*(y-secondMain u) ≤ b) :
    ∀ᶠ u in atTop, u*(sInf (S u)-secondMain u) ∈ Icc a b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),hl,hh] with u hu h₁ h₂
  obtain ⟨y,hy,h⟩ := h₂
  have hb : ∀ z ∈ S u, a/u + secondMain u ≤ z := by
    intro z hz
    rw [← le_sub_iff_add_le,div_le_iff₀' hu]
    exact h₁ _ hz
  constructor
  · rw [← div_le_iff₀' hu,le_sub_iff_add_le]
    exact le_csInf ⟨_,hy⟩ hb
  · exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (csInf_le ⟨_,hb⟩ hy) _) hu.le) h

theorem model_second_interval (hp : Best p)
    (hl : ShapeLower p a) (hh : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, u*(modelInf u-secondMain u) ∈ Icc (4*a-ε) (4*b+ε) := by
  apply scaled_infimum (S := budgets)
  · filter_upwards [model_second_lower hp hl hε] with u hu
    rintro y ⟨μ,m,hμ,hs,rfl⟩
    exact hu hμ hs
  · filter_upwards [model_second_upper hp hh hε] with u hu
    obtain ⟨μ,hμ,_,hs,hc⟩ := hu
    exact ⟨_,⟨_,_,hμ,hs,rfl⟩,hc⟩

theorem prime_second_interval (rh : RiemannHypothesis) (hs : Side s) (hp : Best p)
    (hl : ShapeLower p a) (hh : ShapeUpper p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, u*(primeInf s u-secondMain u) ∈ Icc (4*a-ε) (4*b+ε) := by
  apply scaled_infimum (S := primeCosts s)
  · filter_upwards [prime_second_lower rh hp hl hε] with u hu
    rintro y ⟨ν,hν,hf,rfl⟩
    exact hu hs hν hf
  · filter_upwards [prime_second_upper rh hp hh hε] with u hu
    obtain ⟨ν,hν,hf,_,hc⟩ := hu hs
    exact ⟨_,⟨_,hν,hf,rfl⟩,hc⟩

def ShapeLimit (p : ℝ → ℝ) (c : ℝ) :=
  ∀ ε > 0, ShapeLower p (-c-ε) ∧ ShapeUpper p (-c+ε)

theorem converge_interval {f : ℝ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ u in atTop, f u ∈ Icc (4*(-c-ε)-ε) (4*(-c+ε)+ε)) :
    Tendsto f atTop (𝓝 (-4*c)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h (ε/6) (by positivity)] with u hu
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hu.1,hu.2,he]

theorem ShapeLimit.model (h : ShapeLimit p c) (hp : Best p) :
    Tendsto (fun u ↦ u*(modelInf u-secondMain u)) atTop (𝓝 (-4*c)) :=
  converge_interval fun _ he ↦ model_second_interval hp (h _ he).1 (h _ he).2 he

theorem ShapeLimit.prime (h : ShapeLimit p c) (hp : Best p)
    (rh : RiemannHypothesis) (hs : Side s) :
    Tendsto (fun u ↦ u*(primeInf s u-secondMain u)) atTop (𝓝 (-4*c)) :=
  converge_interval fun _ he ↦ prime_second_interval rh hs hp (h _ he).1 (h _ he).2 he

end Prime

end MathPapers.OneSidedSmoothing
