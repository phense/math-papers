module

public import OneSidedSmoothing.CellContact

/-!
# The Fourier derivative of a primitive cut off at the cell edges
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {p q : ℝ → ℝ} {a b : ℝ}

def edge (g : ℝ → ℝ) : Spectrum := fun t ↦ (g 0:ℂ)-wave t 1*g 1

theorem boundary_edge (g : ℝ → ℝ) : Boundary (edge g) := by
  convert (Boundary.const (g 0)).sub (Boundary.point 1 (g 1)) using 1
  funext t
  simp [edge,atom]

def mode (t x : ℝ) := (t:ℂ)*(-Complex.I) * wave t x

theorem mode_int (t : ℝ) (h : a ≤ b) :
    (∫ x in Ioc a b, mode t x) = wave t a - wave t b := by
  have he : (fun x ↦ wave t x * (box a b x:ℂ)) = (Ioc a b).indicator (wave t) := by
    funext x
    by_cases hx : x ∈ Ioc a b <;> simp [box,hx]
  have hh := box_transform h t
  rw [hat,he,integral_indicator measurableSet_Ioc] at hh
  unfold mode
  rw [integral_const_mul,mul_neg,neg_mul,hh,neg_sub]

theorem Cell.mass (hq : Cell q) :
    (∫ x in Ioc (0:ℝ) 1, q x) = ∫ x, q x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hq.off x
    (fun h ↦ hx ⟨h.1,h.2.le⟩))

theorem Cell.transform (hq : Cell q) (t : ℝ) :
    (∫ x in Ioc (0:ℝ) 1, wave t x*(q x:ℂ)) = hat q t := by
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    rw [hq.off x (fun h ↦ hx ⟨h.1,h.2.le⟩),Complex.ofReal_zero,mul_zero])

theorem mode_primitive (hq : Cell q) (t : ℝ) :
    (∫ x in Ioc (0:ℝ) 1, mode t x * ((∫ y in (0:ℝ)..x, q y : ℝ):ℂ)) =
      hat q t-wave t 1*(∫ y, q y : ℝ) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let G (x y : ℝ) := if y < x then mode t x * (q y:ℂ) else 0
  have hi : Integrable (mode t) μ :=
    ((show Continuous (mode t) by unfold mode wave; fun_prop).intervalIntegrable 0 1).1
  have hj : Integrable (Function.uncurry G) (μ.prod μ) :=
    (hi.mul_prod hq.l1.ofReal.integrableOn).indicator (measurableSet_lt measurable_snd measurable_fst)
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (∫ y, G x y ∂μ) = mode t x * ((∫ y in (0:ℝ)..x, q y : ℝ):ℂ) := by
    change (∫ y in Ioc (0:ℝ) 1, (Iio x).indicator (fun z ↦ mode t x * (q z:ℂ)) y) = _
    have h : Ioc (0:ℝ) 1 ∩ Iio x = Ioo 0 x := by
      ext z
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio,h,intervalIntegral.integral_of_le hx.1.le,
      integral_Ioc_eq_integral_Ioo,integral_const_mul,integral_complex_ofReal]
  have hk (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) :
      (∫ x, G x y ∂μ) = wave t y*(q y:ℂ)-wave t 1*(q y:ℂ) := by
    change (∫ x in Ioc (0:ℝ) 1, (Ioi y).indicator (fun z ↦ mode t z * (q y:ℂ)) x) = _
    have h : Ioc (0:ℝ) 1 ∩ Ioi y = Ioc y 1 := by
      ext z
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hy.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi,h,integral_mul_const,mode_int _ hy.2,sub_mul]
  have hh : Integrable (fun y ↦ wave t y * (q y:ℂ)) μ :=
    hq.l1.norm.integrableOn.mono' (by
      refine AEStronglyMeasurable.mul ?_ hq.l1.ofReal.integrableOn.aestronglyMeasurable
      unfold wave; fun_prop) (ae_of_all _ fun _ ↦ by simp)
  have hd : Integrable (fun y ↦ wave t 1 * (q y:ℂ)) μ :=
    hq.l1.ofReal.integrableOn.const_mul _
  calc
    _ = ∫ x, ∫ y, G x y ∂μ ∂μ := integral_congr_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ (he x hx).symm)
    _ = ∫ y, ∫ x, G x y ∂μ ∂μ := integral_integral_swap hj
    _ = ∫ y, wave t y*(q y:ℂ)-wave t 1*(q y:ℂ) ∂μ :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hk)
    _ = _ := by
      rw [integral_sub hh hd,integral_const_mul,integral_complex_ofReal]
      unfold μ
      rw [hq.transform,hq.mass]

theorem Cell.edge_jet {g : ℝ → ℝ} (hp : Cell p) (hq : Cell q)
    (hg : ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → p x = g x)
    (he : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ y in (0:ℝ)..x, q y) :
    jet (hat p) = hat q + edge g := by
  funext t
  have hh : (fun x ↦ mode t x * (p x:ℂ)) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun x ↦ mode t x * (g 0:ℂ)+mode t x * ((∫ y in (0:ℝ)..x, q y : ℝ):ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hg,
      ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff])] with x hx h1 h2
    rw [h1 ⟨hx.1,lt_of_le_of_ne hx.2 h2⟩,he x ⟨hx.1.le,hx.2⟩,Complex.ofReal_add,mul_add]
  have hc : Continuous (mode t) := by unfold mode wave; fun_prop
  have hi := intervalIntegral.continuous_primitive (interval_of_square hq.l2) 0
  have hu := he 1 ⟨zero_le_one,le_rfl⟩
  rw [intervalIntegral.integral_of_le zero_le_one,hq.mass] at hu
  rw [jet,← hp.transform,← integral_const_mul]
  simp_rw [← mul_assoc]
  change (∫ x in Ioc (0:ℝ) 1, mode t x * (p x:ℂ)) = _
  have hj : IntegrableOn (fun x ↦ mode t x * (g 0:ℂ)) (Ioc (0:ℝ) 1) :=
    ((hc.mul continuous_const).intervalIntegrable 0 1).1
  have hk : IntegrableOn (fun x ↦ mode t x * ((∫ y in (0:ℝ)..x, q y : ℝ):ℂ))
      (Ioc (0:ℝ) 1) :=
    ((hc.mul (Complex.continuous_ofReal.comp hi)).intervalIntegrable 0 1).1
  rw [integral_congr_ae hh,integral_add hj hk,integral_mul_const,mode_int t zero_le_one,
    mode_primitive hq,wave_zero,Pi.add_apply,edge,hu,Complex.ofReal_add]
  ring

theorem anchor_jet {F G A : Spectrum} (hp : Cell p) (hq : Cell q)
    (hF : Contact F p) (hG : Readout G q)
    (hi : MemLp G 2) (ha : Boundary A) (he : jet F = G+A) :
    jet (hat p) = hat q + edge (anchor p q) :=
  hp.edge_jet hq (anchor_ae hp hq hF hG hi ha he) (by intro x _; simp [anchor])

end Entire

end MathPapers.OneSidedSmoothing
