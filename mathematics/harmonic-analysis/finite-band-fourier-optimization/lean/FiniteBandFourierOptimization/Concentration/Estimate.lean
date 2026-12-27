-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Concentration.Rotation
public import FiniteBandFourierOptimization.Concentration.Triangle
public import FiniteBandFourierOptimization.Duality.Offsets

/-!
# Real-part estimate and local concentration for a cost sublevel

The optimizer enters only through the compact supporting tests. The law
being estimated may be continuous, singular or atomic.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace MathPapers.FiniteBandFourierOptimization.Fejer

open Plane

variable {p : ℝ → ℝ} {μ : Measure ℝ} {t T s ε : ℝ}

def shifted (p : ℝ → ℝ) (T s : ℝ) := modulate (compactPhase p 1 T) s

theorem translated_loss (hp : Best p) (hμ : LawAt μ 1) (hT : 1 ≤ T)
    (hc : shortCost μ T ≤ fullValue + ε/T) (hs : 0 ≤ s) :
    IntegrableOn (loss (shifted p T s) μ) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, loss (shifted p T s) μ t) ≤ (2*π+ε)/T+s := by
  have := hμ.1
  have ht := one_pos.trans_le hT
  let A := fullValue + 1 - 2*π/T - s
  have hb (x : ℝ) (hx : 0 ≤ x) : A-x ≤ bill (shifted p T s) x := by
    have hh := compact_minorant hp one_pos ht (x+s) (add_nonneg hx hs)
    rw [shifted, modulate_bill]
    simp only [intercept, log_one, sub_zero, div_one, neg_one_mul] at hh
    unfold A
    linarith only [hh]
  have hq := (compact_screen hp.1 one_pos ht).modulate s
  have hi : Integrable (bill (shifted p T s)) μ := (hq.weak hT hμ).1
  have hj : Integrable (fun x : ℝ ↦ x) μ := hμ.2.2.1
  have hl := integral_mono_ae ((integrable_const A).sub hj) hi (hμ.2.1.mono fun x ↦ hb x)
  rw [integral_sub' (integrable_const A) hj, integral_const, probReal_univ, one_smul,
    hμ.2.2.2] at hl
  obtain ⟨hloss,he⟩ := hq.account hT hμ
  refine ⟨hloss, ?_⟩
  unfold shifted A at hl
  unfold shifted
  rw [he, add_div]
  linarith only [hl,hc]

def losses (p : ℝ → ℝ) (μ : Measure ℝ) (T t : ℝ) :=
  T * (loss (compactPhase p 1 T) μ t + loss (shifted p T (π/T)) μ t)

theorem loss_budget (hp : Best p) (hμ : LawAt μ 1) (hT : 1 ≤ T)
    (hc : shortCost μ T ≤ fullValue + ε/T) :
    IntegrableOn (losses p μ T) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, losses p μ T t) ≤ 5*π + 2*ε := by
  have ht := one_pos.trans_le hT
  obtain ⟨hi,ha⟩ := translated_loss hp hμ hT hc (le_refl 0)
  obtain ⟨hj,hb⟩ := translated_loss hp hμ hT hc (show 0 ≤ π/T by positivity)
  have he : shifted p T 0 = compactPhase p 1 T := by funext t; simp [shifted,modulate]
  rw [he, add_zero] at ha
  rw [he] at hi
  refine ⟨(hi.add hj).const_mul T, ?_⟩
  unfold losses
  rw [integral_const_mul, integral_add hi hj]
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) ht.le).trans_eq ?_
  field_simp
  ring

theorem pointwise (hp : Window p) (μ : Measure ℝ) [IsProbabilityMeasure μ] (ht : t ∈ Ioc 0 T) :
    2 * weight T t * |(charFun μ t).re| + weight T t * (charFun μ t ^ 2).re ≤
      32 * losses p μ T t + 16 * profileEnergy p t := by
  have hT := ht.1.trans_le ht.2
  let q := compactPhase p 1 T
  have hm := compact_screen hp one_pos hT
  have he : (‖charFun μ t‖-(q t*charFun μ t).re) +
      (‖charFun μ t‖-(wave t (π/T)*q t*charFun μ t).re) = t/T*losses p μ T t := by
    unfold losses loss shifted modulate q
    have := ht.1
    field_simp
  have hb : ‖q t-(-Complex.I)‖ ≤ 2*π*(t/T)+2*‖hat p (1/first (smooth p)*t)‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (cutoff_offset hp one_pos hT ht.1) (phase_offset p _ _))
  have hh := real_control (norm_charFun_le_one t) (hm.norm t) (wave_norm _ _)
    (div_pos ht.1 hT) (half_turn ht) he hb
  have hn : 0 ≤ losses p μ T t :=
    mul_nonneg hT.le (add_nonneg (hm.loss_nonneg _ ht.1) ((hm.modulate _).loss_nonneg _ ht.1))
  have hy : 0 ≤ profileEnergy p t := sq_nonneg _
  rw [mul_right_comm 2, mul_comm _ (weight T t), ← mul_add]
  exact (mul_le_mul_of_nonneg_left hh (weight_mem ht).1).trans
    (mul_le_of_le_one_left (by positivity) (weight_mem ht).2)

/-- A bound for the real part without the logarithmic loss of the modulus. -/
theorem real_average (hμ : LawAt μ 1) (hT : 1 ≤ T)
    (hc : shortCost μ T ≤ fullValue + ε/T) :
    (∫ t in Ioc 0 T, 2 * weight T t * |(charFun μ t).re|) ≤ 1024 + 64*ε := by
  have := hμ.1
  obtain ⟨p,hp⟩ := exists_best
  obtain ⟨hl,ha⟩ := loss_budget hp hμ hT hc
  obtain ⟨he,hb⟩ := energy_budget hp T
  have hi : IntegrableOn (fun t ↦ 2 * weight T t * |(charFun μ t).re|) (Ioc 0 T) :=
    (show Continuous (fun t ↦ 2 * weight T t * |(charFun μ t).re|)
      by unfold weight; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t ↦ weight T t * (charFun μ t ^ 2).re) (Ioc 0 T) :=
    (show Continuous (fun t ↦ weight T t * (charFun μ t ^ 2).re)
      by unfold weight; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := setIntegral_mono_on (hi.add hj) ((hl.const_mul 32).add (he.const_mul 16))
    measurableSet_Ioc fun t ht ↦ pointwise hp.1 μ ht
  rw [integral_add' hi hj,integral_add' (hl.const_mul _) (he.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  linarith only [hh, ha, hb, pi_lt_d2, convolution_sign μ (one_pos.trans_le hT)]

theorem sublevel_atom (hμ : LawAt μ 1) (hT : 1 ≤ T)
    (hc : shortCost μ T ≤ fullValue + ε/T) (x : ℝ) :
    μ.real {x} ≤ (2048+128*ε)/T := by
  have := hμ.1
  have ht := one_pos.trans_le hT
  have hh := local_mass μ ht x (measurableSet_singleton x) (b:=T/2) (by
    rintro y rfl
    rw [sub_self, triangle_zero ht])
  rw [le_div_iff₀ ht]
  linarith only [hh.trans (real_average hμ hT hc)]

theorem sublevel_interval (hμ : LawAt μ 1) (hT : 1 ≤ T)
    (hc : shortCost μ T ≤ fullValue + ε/T) (x : ℝ) :
    μ.real (Icc (x-1/T) (x+1/T)) ≤ (4096+256*ε)/T := by
  have := hμ.1
  have ht := one_pos.trans_le hT
  have hh := local_mass μ ht x (measurableSet_Icc (a:=x-1/T) (b:=x+1/T)) (b:=T/4) (by
    intro y hy
    exact triangle_floor ht (abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩))
  rw [le_div_iff₀ ht]
  linarith only [hh.trans (real_average hμ hT hc)]

end MathPapers.FiniteBandFourierOptimization.Fejer
