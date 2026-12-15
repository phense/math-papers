module

public import OneSidedSmoothing.SignedDifference

/-!
# Approximating tangents by explicit paths of probability densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v g : ℝ → ℝ} {a d t : ℝ}

theorem Pulse.direction (hg : Pulse v g) (hv : Tangent v) : Direction v := by
  refine ⟨hv,hg.hat_two.norm.integrable_sq.congr (ae_of_all _ fun t ↦ ?_)⟩
  simp only [jetWeight,hg.relation,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,mul_pow,sq_abs]

theorem roll_zero (hv : Tangent v) (d : ℝ) : (∫ x, roll d v x) = 0 := by
  have he := roll_hat hv.l1 d 0
  rw [hat_zero,hat_zero v,hv.zero,Complex.ofReal_zero,mul_zero] at he
  exact_mod_cast he

theorem roll_tangent (hv : Tangent v) (ho : ∀ x, x ∉ Ioo (0:ℝ) a → v x = 0)
    (hd : a+d ≤ 1) : Tangent (roll d v) := by
  refine ⟨roll_both hv.toBoth d,?_,roll_zero hv d⟩
  exact fun x hx ↦ roll_off ho d x (fun h ↦ hx ⟨h.1,h.2.trans_le hd⟩)

theorem double_pulse (hv : Tangent v) (ho : ∀ x, x ∉ Ioo (0:ℝ) a → v x = 0)
    (hd : 0 < d) (ha : a+3*d ≤ 1) :
    Direction (roll d (roll d v)) ∧ Pulse (roll d (roll d v)) (difference d (roll d v)) := by
  have hr := roll_tangent hv ho (by linarith : a+d ≤ 1)
  have ho' := roll_off ho d
  have hs := roll_tangent hr ho' (by linarith : a+d+d ≤ 1)
  have hh : Pulse (roll d (roll d v)) (difference d (roll d v)) := by
    refine ⟨⟨difference_both hr.toBoth d,?_,difference_mass hr.toBoth d⟩,
      difference_centered hr d,?_,?_,difference_relation hr.toBoth hd⟩
    · exact fun x hx ↦ difference_off ho' hd x (fun h ↦ hx ⟨h.1,by linarith [h.2]⟩)
    · let B := d⁻¹ * ∫ x, |v x|
      refine ⟨d,hd,d⁻¹*(B+B),fun x ↦ ⟨?_,fun hx ↦ ?_⟩⟩
      · rw [difference,amplify,Pi.sub_apply,slide,abs_mul,abs_of_pos (inv_pos.mpr hd)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (roll_bound hv.toBoth hd _) (roll_bound hv.toBoth hd _))) (by positivity)
      · exact difference_off ho' hd x (fun h ↦ by linarith [h.2])
    · have h₀ : 0 ≤ ∫ x, |v x| := integral_nonneg (fun _ ↦ abs_nonneg _)
      refine ⟨d⁻¹*2*(d⁻¹*2)*(∫ x, |v x|),by positivity,fun t ht ↦ ?_⟩
      refine (mul_le_mul_of_nonneg_left (difference_norm hr.toBoth hd t) ht.le).trans ?_
      rw [roll_hat hv.l1,norm_mul]
      have he := mul_le_mul (cell_decay hd ht) (hat_bound v t)
        (norm_nonneg _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left he (inv_pos.mpr hd).le]
  exact ⟨hh.direction hs,hh⟩

def shrink (d : ℝ) := 1-3*d
def rounded (v : ℝ → ℝ) (d : ℝ) := roll d (roll d (stretch (shrink d) v))

theorem shrink_bounds (hd : d ∈ Ioc (0:ℝ) (1/6)) : shrink d ∈ Icc (1/2:ℝ) 1 := by
  unfold shrink
  constructor <;> linarith only [hd.1,hd.2]

theorem rounded_pulse (hv : Tangent v) (hd : d ∈ Ioc (0:ℝ) (1/6)) :
    Direction (rounded v d) ∧
    Pulse (rounded v d) (difference d (roll d (stretch (shrink d) v))) := by
  obtain ⟨hl,hh⟩ := shrink_bounds hd
  have hr : 0 < shrink d := by linarith
  have ho (x : ℝ) (hx : x ∉ Ioo (0:ℝ) (shrink d)) :
      stretch (shrink d) v x = 0 := by
    rw [stretch,hv.off, mul_zero]
    intro h
    apply hx
    refine ⟨pos_of_mul_pos_right h.1 (inv_pos.mpr hr).le,?_⟩
    simpa using (inv_mul_lt_iff₀ hr).mp h.2
  have ht : Tangent (stretch (shrink d) v) :=
    ⟨hv.toBoth.stretch hr,fun x hx ↦ ho x (fun h ↦ hx ⟨h.1,h.2.trans_le hh⟩),
      by rw [stretch_mass hr,hv.zero]⟩
  exact double_pulse ht ho hd.1 (by unfold shrink;linarith)

theorem rounded_hat (hv : Tangent v) (hd : 0 < shrink d) (t : ℝ) :
    hat (rounded v d) t = (hat (cell d) t)^2 * hat v (shrink d*t) := by
  rw [rounded,roll_hat (roll_both (hv.toBoth.stretch hd) _).l1,
    roll_hat (hv.toBoth.stretch hd).l1,hat_stretch hd,sq,mul_assoc]

end Response

end MathPapers.OneSidedSmoothing
