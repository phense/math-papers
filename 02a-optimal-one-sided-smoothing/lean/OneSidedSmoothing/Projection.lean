module

public import OneSidedSmoothing.Clip

/-!
# Variational inequality for the clipped projected step
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

def pairing (s v : ℝ → ℝ) : ℝ := ∫ x, potential s x * v x

variable {p s q v : ℝ → ℝ}

theorem Window.pairing_fourier (hs : Window s) (hv : Tangent v) :
    (∫ t, slope (hat s t) (hat v t)) = 2*π * pairing s v :=
  hs.pair hv.toBoth hv.left

theorem Window.pairing_split (hs : Window s) (hq : Window q) (hp : Window p) :
    pairing s (q-p) = pairing s (q-s) + pairing s (s-p) := by
  simp only [pairing, Pi.sub_apply, mul_sub,
    integral_sub (hs.potential_integrable hq.toBoth) (hs.potential_integrable hp.toBoth),
    integral_sub (hs.potential_integrable hq.toBoth) (hs.potential_integrable hs.toBoth),
    integral_sub (hs.potential_integrable hs.toBoth) (hs.potential_integrable hp.toBoth)]
  ring

theorem Best.pairing_lower (hp : Best p) (hs : Window s) :
    squareMass (s-p) ≤ 32000000 * pairing s (s-p) := by
  have hh := hs.supporting hp.1
  have he : (∫ x, potential s x * (p x - s x)) = - pairing s (s-p) := by
    unfold pairing
    rw [← integral_neg]
    congr 1
    ext x
    rw [Pi.sub_apply]; ring
  rw [he] at hh
  have hn : 0 ≤ pairing s (s-p) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*π)
    linarith [hp.2 s hs]
  linarith [hp.growth hs, mul_le_mul_of_nonneg_right pi_lt_four.le hn]

theorem Window.clip_point (hp : Window p) (s : ℝ → ℝ) (b x : ℝ) :
    let q := clip s b x
    1000 * (q-p x)^2 + 1000 * (q-s x)^2 + 2 * (potential s x * (q-p x)) ≤
      1000 * (s x-p x)^2 - (2000*b)*(q-p x) := by
  dsimp only
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · rw [clip,indicator_of_mem h]
    rcases le_total (s x - potential s x/1000 - b) 0 with ht | ht
    · rw [max_eq_right ht]
      linarith [mul_nonpos_of_nonpos_of_nonneg ht (hp.nn x)]
    · rw [max_eq_left ht]
      exact le_of_eq (by ring)
  · rw [clip_off s b x h,hp.off x h]
    exact le_of_eq (by ring)

theorem Window.projection (hs : Window s) (hp : Window p)
    {b : ℝ} (hb : clipMass s b = 1) (he : q = clip s b) :
    1000 * squareMass (q-p) + 1000 * squareMass (q-s) +
      2 * pairing s (q-p) ≤ 1000 * squareMass (s-p) := by
  have hq : Window q := he.symm ▸ hs.clip_window hb
  have hv := hq.difference hp
  have hi := hv.l2.integrable_sq
  have hj := (hq.difference hs).l2.integrable_sq
  have hk := (hs.difference hp).l2.integrable_sq
  have ht := hs.potential_integrable hv.toBoth
  have hu : Integrable (fun x ↦ 1000 * (q-p) x ^ 2 + 1000 * (q-s) x ^ 2) :=
    (hi.const_mul _).add (hj.const_mul _)
  have hh := integral_mono (hu.add (ht.const_mul 2))
    ((hk.const_mul 1000).sub (hv.l1.const_mul (2000*b))) (fun x ↦ by
      rw [he]; exact hp.clip_point s b x)
  have hz : (∫ x, q x - p x) = 0 := hv.zero
  simp only [Pi.sub_apply] at hi hj hk ht hu
  simp only [Pi.add_apply, Pi.sub_apply, integral_add hu (ht.const_mul _),
    integral_add (hi.const_mul _) (hj.const_mul _),
    integral_sub (hk.const_mul _) ((show Integrable (fun x ↦ q x - p x) from hv.l1).const_mul _),
    integral_const_mul, hz, mul_zero, sub_zero] at hh
  exact hh

end MathPapers.OneSidedSmoothing
