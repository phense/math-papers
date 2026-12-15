module

public import SignedAbelRemainder.Moments

/-! # A sector excluding cancellation in quadratic and cubic moments -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate
open Complex (ZetaZeroSupport zetaZeroMult)

/-- An open sector about the negative real axis. -/
def InSector (z : ℂ) : Prop := 3 * |z.im| < -z.re

lemma amplitude_sector (rh : RiemannHypothesis) (ρ : ZetaZeroSupport) :
    InSector (amplitude ρ) := by
  have hm : 0 < (zetaZeroMult ρ : ℝ) := by exact_mod_cast Complex.zetaZeroMult_pos ρ
  have hn : (ρ:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [zero_norm rh ρ])
  have hd := Complex.normSq_pos.mpr (pow_ne_zero 2 hn)
  have he : ((ρ:ℂ)^2).im = (ρ:ℂ).im := by
    rw [sq,Complex.mul_im,zero_real rh]
    ring
  have hb : 3 * |(ρ:ℂ).im| < -((ρ:ℂ)^2).re := by
    rw [sq,Complex.mul_re,zero_real rh]
    nlinarith [zero_ordinate rh ρ,sq_abs (ρ:ℂ).im]
  simp only [InSector,amplitude,one_div,Complex.mul_im,Complex.mul_re,Complex.natCast_im,
    Complex.natCast_re,zero_mul,sub_zero,add_zero,Complex.inv_re,Complex.inv_im,he]
  rw [abs_mul,abs_of_pos hm,abs_div,abs_neg,abs_of_pos hd]
  field_simp
  linarith

variable {x y z : ℂ}

lemma InSector.re_neg (hx : InSector x) : x.re < 0 := by
  unfold InSector at hx
  linarith [abs_nonneg x.im]

lemma InSector.conj (hx : InSector x) : InSector (conj x) := by
  simpa only [InSector,Complex.conj_re,Complex.conj_im,abs_neg] using hx

lemma InSector.bound (hx : InSector x) (hy : InSector y) :
    3 * |x.im * y.im| < x.re * y.re := by
  have hh := mul_lt_mul_of_nonneg (show 3 * |x.im| < -x.re from hx)
    (show 3 * |y.im| < -y.re from hy) (by positivity) (by positivity)
  rw [abs_mul]
  nlinarith [mul_nonneg (abs_nonneg x.im) (abs_nonneg y.im)]

lemma InSector.pair_pos (hx : InSector x) (hy : InSector y) : 0 < (x*y).re := by
  rw [Complex.mul_re]
  linarith [hx.bound hy,le_abs_self (x.im*y.im),abs_nonneg (x.im*y.im)]

lemma InSector.triple_bound (hx : InSector x) (hy : InSector y) (hz : InSector z) :
    3 * -(x.im * y.im * z.re) < -(x.re * y.re * z.re) := by
  have h := mul_lt_mul_of_pos_right (hx.bound hy) (neg_pos.mpr hz.re_neg)
  have ha := neg_le_abs (x.im * y.im * z.re)
  rw [abs_mul,abs_of_neg hz.re_neg] at ha
  linarith

theorem InSector.triple_neg (hx : InSector x) (hy : InSector y) (hz : InSector z) :
    (x*y*z).re < 0 := by
  rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
  linarith [hx.triple_bound hy hz,hx.triple_bound hz hy,hy.triple_bound hz hx]

end
end MathPapers.SignedAbel
