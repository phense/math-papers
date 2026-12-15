module

public import OneSidedSmoothing.FourierCompact
public import OneSidedSmoothing.ResponseNorm
public import OneSidedSmoothing.ShapePrice

/-!
# Rescaled competitors at bounded second-order cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

structure Sample (p : ℝ → ℝ) where
  L : ℝ
  ν : Measure ℝ
  u : ℝ → ℝ
  pos : 0 < L
  lawAt : LawAt ν (first (smooth p))
  finite : FiniteCost ν
  logs : IntegrableOn (logKernel ν) (Ioi 0)
  varies : Variation ν (law (smooth p)) u

variable {p : ℝ → ℝ} {M b : ℝ}

def amplify (L : ℝ) (u : ℝ → ℝ) (x : ℝ) := L * u x

theorem amplify_hat (L : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    hat (amplify L u) t = (L:ℂ) * hat u t := by
  rw [hat,hat,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [amplify,Complex.ofReal_mul];ring)

def Sample.signal (s : Sample p) := amplify s.L s.u
def Sample.delta (s : Sample p) := J s.ν - J (law (smooth p))
def Sample.score (s : Sample p) := s.L * shapeChange p s.L s.ν

theorem Sample.both (s : Sample p) : Both s.signal :=
  ⟨s.varies.l1.const_mul _,s.varies.both.l2.const_mul _⟩

theorem Sample.transform (s : Sample p) (t : ℝ) :
    hat s.signal t = (s.L:ℂ) * hat s.u t := amplify_hat _ _ _

theorem Sample.zero (s : Sample p) (hp : Window p) :
    (∫ x, s.signal x) = 0 := by
  unfold signal amplify
  rw [integral_const_mul,s.varies.integral s.lawAt hp.smooth_window.at_first,sub_self,mul_zero]

theorem Sample.exterior (s : Sample p) (hp : Best p)
    (h : s.L^2*s.delta ≤ M) :
    (∫ x, |s.signal x - crop s.signal x|) ≤ 50*M/s.L := by
  have he (x : ℝ) : s.signal x - crop s.signal x =
      s.L * OneSidedSmoothing.exterior s.u x := by
    rcases le_or_gt x 0 with hx|hx
    · simp [crop,signal,amplify,s.varies.left _ hx,OneSidedSmoothing.exterior,
        show ¬1 ≤ x by linarith]
    rcases lt_or_ge x 1 with h₁|h₁
    · simp [crop_eq,OneSidedSmoothing.exterior,h₁.not_ge,hx,h₁]
    · simp [crop_off _ _ (show x ∉ Ioo (0:ℝ) 1 from fun h' ↦ h₁.not_gt h'.2),
        OneSidedSmoothing.exterior,h₁,signal,amplify]
  have hh : (∫ x, |s.signal x - crop s.signal x|) = s.L * outsideMass s.u := by
    rw [outsideMass,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [s.varies.exterior_bounds hp.1] with x hx
    rw [he,abs_of_nonneg (mul_nonneg s.pos.le hx.1)]
  rw [hh,le_div_iff₀ s.pos]
  unfold delta at h
  linarith only [h,mul_le_mul_of_nonneg_left (hp.exterior_gap s.varies s.lawAt s.finite)
    (sq_nonneg s.L)]

theorem Sample.mass (s : Sample p) (hp : Best p) (h : s.L^2*s.delta ≤ M) :
    (s.L*tailDistance s.ν (law (smooth p)))^2 + squareMass s.signal ≤
      50000000000 * M := by
  have he : squareMass s.u = tailSquare s.ν (law (smooth p)) :=
    integral_congr_ae (s.varies.rep.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  have he' : squareMass s.signal = s.L^2 * tailSquare s.ν (law (smooth p)) := by
    rw [← he]
    simp only [squareMass,signal,amplify,mul_pow,integral_const_mul]
  rw [he',mul_pow,← mul_add]
  unfold delta at h
  linarith only [h,mul_le_mul_of_nonneg_left (hp.stability_base s.lawAt s.finite)
    (sq_nonneg s.L)]

theorem Sample.coercive (s : Sample p) (hp : Best p) (hL : 2000000000000 ≤ s.L)
    (hb : s.score ≤ b) : s.L^2 * s.delta ≤ 2*(b+logSlack p) := by
  have hh := weighted_shape hp s.lawAt s.finite s.logs hL
  have he := mul_le_mul_of_nonneg_left hh s.pos.le
  rw [mul_sub,mul_div_cancel₀ _ s.pos.ne'] at he
  unfold delta
  unfold score shapeChange at hb
  linarith only [he,hb]

end Response

end MathPapers.OneSidedSmoothing
