module

public import OneSidedSmoothing.SineArea

/-!
# Two separated translates with a strictly positive sine area
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v w : ℝ → ℝ} {a : ℝ}

theorem bump :
    ∃ v w, Window v ∧ Both w ∧ (∀ x, x ∉ Ioo (0:ℝ) (1/4) → v x = 0) ∧
      ∀ t, hat w t = (t:ℂ)*Complex.I*hat v t := by
  let d : ℝ := 1/16
  have hd : 0 < d := by unfold d;norm_num
  have ho (x : ℝ) (hx : x ∉ Ioo (0:ℝ) (1/8)) : cell d x = 0 := by
    have hh : x ∉ Ioc (0:ℝ) d := fun h ↦ hx ⟨h.1,h.2.trans_lt (by unfold d;norm_num)⟩
    simp [cell,amplify,Regularity.box,hh]
  have hs (x : ℝ) (hx : x ∉ Ioo (0:ℝ) (1/4)) : roll d (cell d) x = 0 :=
    roll_off ho _ x (fun h ↦ hx ⟨h.1,h.2.trans (by unfold d;norm_num)⟩)
  refine ⟨roll d (cell d),difference d (cell d),?_,difference_both (cell_both d) d,hs,
    difference_relation (cell_both d) hd⟩
  refine ⟨roll_both (cell_both d) d,?_,fun x hx ↦
    hs x (fun h ↦ hx ⟨h.1,h.2.trans (by norm_num)⟩),?_⟩
  · intro x
    rw [roll_value]
    exact integral_nonneg (fun _ ↦ mul_nonneg (cell_nn hd _) (cell_nn hd _))
  · have he := roll_hat (cell_both d).l1 d 0
    rw [hat_zero,hat_zero,cell_mass hd,Complex.ofReal_one,mul_one] at he
    exact_mod_cast he

def separated (v : ℝ → ℝ) := slide (1/4) v - slide (3/4) v

theorem separated_both (hv : Both v) : Both (separated v) :=
  (slide_both hv _).sub (slide_both hv _)

theorem separated_transform (hv : Both v) (t : ℝ) :
    hat (separated v) t = (wave t (1/4)-wave t (3/4))*hat v t := by
  rw [separated,hat_sub (slide_both hv _).l1 (slide_both hv _).l1,
    slide_hat,slide_hat,sub_mul]

theorem separated_direction (hv : Window v) (hw : Both w)
    (ho : ∀ x, x ∉ Ioo (0:ℝ) (1/4) → v x = 0)
    (he : ∀ t, hat w t = (t:ℂ)*Complex.I*hat v t) : Direction (separated v) := by
  refine ⟨⟨separated_both hv.toBoth,?_,?_⟩,
    (separated_both hw).hat_two.norm.integrable_sq.congr (ae_of_all _ fun t ↦ ?_)⟩
  · intro x hx
    have hh (a : ℝ) (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) : slide a v x = 0 :=
      ho _ (fun h ↦ hx ⟨by linarith [h.1],by linarith [h.2]⟩)
    rw [separated,Pi.sub_apply,hh _ le_rfl (by norm_num),hh _ (by norm_num) le_rfl,sub_zero]
  · rw [separated,integral_sub' (slide_both hv.toBoth _).l1 (slide_both hv.toBoth _).l1]
    unfold slide
    rw [integral_sub_right_eq_self,integral_sub_right_eq_self,sub_self]
  · have hh : hat (separated w) t = (t:ℂ)*Complex.I*hat (separated v) t := by
      rw [separated_transform hw,separated_transform hv.toBoth,he,mul_left_comm]
    simp only [jetWeight,hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      mul_one,mul_pow,sq_abs]

end Response

end MathPapers.OneSidedSmoothing
