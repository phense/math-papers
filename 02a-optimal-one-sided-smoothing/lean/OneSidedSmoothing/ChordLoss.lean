module

public import OneSidedSmoothing.WindowMoment

/-!
# A quantitative loss in the low-frequency chord bound
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

theorem cos_upper {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x^2/2 + x^4/24 := by
  let f (z : ℝ) := 1 - z^2/2 + z^4/24 - cos z
  have hd (z : ℝ) : HasDerivAt f (-z+z^3/6+sin z) z := by
    unfold f
    convert (((((hasDerivAt_id' z).pow 2).div_const 2).const_sub 1).add
      (((hasDerivAt_id' z).pow 4).div_const 24)).sub (hasDerivAt_cos z) using 1
    norm_num
    ring
  have hh : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hd z).hasDerivWithinAt)
    (fun z hz ↦ by linarith [sin_ge_sub_cube (mem_Ici.mp (interior_subset hz))])
  have he := hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa [f,sub_nonneg] using he

theorem sin_upper {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  let f (z : ℝ) := z - z^3/6 + z^5/120 - sin z
  have hd (z : ℝ) : HasDerivAt f (1-z^2/2+z^4/24-cos z) z := by
    unfold f
    convert (((hasDerivAt_id' z).sub (((hasDerivAt_id' z).pow 3).div_const 6)).add
      (((hasDerivAt_id' z).pow 5).div_const 120)).sub (hasDerivAt_sin z) using 1
    norm_num
    ring
  have hh : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hd z).hasDerivWithinAt)
    (fun z hz ↦ sub_nonneg.mpr (cos_upper (mem_Ici.mp (interior_subset hz))))
  have he := hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa [f,sub_nonneg] using he

theorem chord_exact {t x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 4) :
    ‖1-wave t x‖ = 2*sin (t*x/2) := by
  have hn := mul_pos ht.1 hx.1
  have hu := mul_le_of_le_one_right ht.1.le hx.2.le
  have hs := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hn.le (by norm_num : (0:ℝ) ≤ 2))
    (by linarith [pi_gt_three,ht.2])
  have he : ‖1-wave t x‖^2 = (2*sin (t*x/2))^2 := by
    have hh := Complex.sq_norm (wave t x)
    rw [wave_norm,Complex.normSq_apply] at hh
    have hc : (wave t x).re = 1 - 2*sin (t*x/2)^2 := by
      rw [wave,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
      have hu := cos_two_mul' (t*x/2)
      rw [show 2*(t*x/2) = t*x by ring] at hu
      linarith [sin_sq_add_cos_sq (t*x/2)]
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    linarith
  nlinarith [norm_nonneg (1-wave t x)]

theorem chord_upper {t x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 4) :
    ‖1-wave t x‖ ≤ t*x - (t^3*(1/24-t^2/1920))*x^3 := by
  rw [chord_exact hx ht]
  have hl := sin_upper (show 0 ≤ t*x/2 from div_nonneg (mul_nonneg ht.1.le hx.1.le) (by norm_num))
  have hk : x^5 ≤ x^3 := pow_le_pow_of_le_one hx.1.le hx.2.le (by decide)
  linarith only [hl,mul_le_mul_of_nonneg_left hk (pow_nonneg ht.1.le 5)]

variable {p : ℝ → ℝ} {t : ℝ}

theorem chord_average (hp : Window p) (ht : t ∈ Ioc (0:ℝ) 4) :
    ‖1-hat p t‖ ≤ t*first p - (t^3*(1/24-t^2/1920)) * ∫ x, x^3 ∂law p := by
  have := hp.prob
  have hi : Integrable (wave t) (law p) :=
    (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop) (ae_of_all _ fun _ ↦ by simp)
  have he : (∫ x, (1-wave t x) ∂law p) = 1-hat p t := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      ← hp.char,charFun_apply_real]; rfl
  have hm : Integrable (fun x ↦ x) (law p) := hp.at_first.2.2.1
  have hh := integral_mono_ae ((integrable_const 1).sub hi).norm
    ((hm.const_mul t).sub ((power_int hp 3).const_mul (t^3*(1/24-t^2/1920))))
    (hp.support.mono fun _ hx ↦ chord_upper hx ht)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (hm.const_mul _) ((power_int hp 3).const_mul _),
    integral_const_mul _ (fun x : ℝ ↦ x),integral_const_mul,hp.at_first.2.2.2] at hh
  rw [← he]
  exact (norm_integral_le_integral_norm _).trans hh

def lossPoly (m t : ℝ) := m^2 * (1/6-t^2/480)

theorem low_frequency_loss (hp : Window p) (ht : t ∈ Ioc (0:ℝ) 4) :
    t^2 * lossPoly (first (smooth p)) t ≤ 1-‖charFun (law (smooth p)) t‖ := by
  have hh := chord_average hp ht
  rw [smooth_norm hp ht.1] at hh
  have hk : 0 ≤ 1/24 - t^2/1920 := by nlinarith [ht.1,ht.2]
  apply (mul_le_mul_iff_right₀ (mul_pos hp.first_pos ht.1)).mp
  unfold lossPoly
  linarith only [hh,mul_le_mul_of_nonneg_left (cubic_moment hp)
    (mul_nonneg (pow_nonneg ht.1.le 3) hk)]

end LogModulus

end MathPapers.OneSidedSmoothing
