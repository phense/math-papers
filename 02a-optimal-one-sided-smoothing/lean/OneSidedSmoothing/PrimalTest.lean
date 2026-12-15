module

public import OneSidedSmoothing.PrimalCost

/-!
# Reciprocal polynomial tests for a primal histogram
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def omitZero : Vec → Vec
  | [] => []
  | _::l => 0 :: l.map (fun x ↦ |x|)

theorem omitZero_length (l : Vec) : (omitZero l).length = l.length := by
  cases l <;> simp [omitZero]

theorem omitZero_nn (l : Vec) : ∀ x ∈ omitZero l, 0 ≤ x := by
  cases l with
  | nil => simp [omitZero]
  | cons x l =>
    simp only [omitZero,List.mem_cons,List.mem_map]
    rintro _ (rfl | ⟨y,_,rfl⟩)
    · exact le_rfl
    · exact abs_nonneg _

theorem dot_abs (l : Vec) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    dot l f ≤ dot (l.map (fun x ↦ |x|)) f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.map_cons,dot,dot]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le_abs_self x) (hf 0))
      (ih _ (fun i ↦ hf _))

theorem omitZero_le (l : Vec) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    cosine l 0 t ≤ cosine (omitZero l) 0 t := by
  cases l with
  | nil => exact le_rfl
  | cons x l =>
    rw [cosine,omitZero,cosine,dot,dot,show loss (gap 0 0) t = 0 by simp [loss,gap],
      mul_zero,mul_zero]
    exact add_le_add le_rfl (dot_abs _ _ (fun _ ↦ loss_nonneg _ ht))

variable {b : ℤ} {u v w y z : Vec} {t : ℝ}

theorem square_cosine (h : 2*(size u * size u) < b) (t : ℝ) :
    cosine (correlate b u) u.length t =
      ((total u:ℝ)^2-‖poly u t‖^2)/(2*sin (t/2)) := by
  rw [cosine_value,total_correlation h,correlation h,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,wave_norm,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_re,
    Int.cast_pow]

theorem reciprocal_error (h : 2*(size u * size v) < b) (ht : t ∈ Ioc 0 π) :
    (total u:ℝ)*total v - ‖poly u t‖ * ‖poly v t‖ ≤
      cosine (omitZero (multiply b u v)) 0 t * (2*sin (t/2)) := by
  have hh := omitZero_le (multiply b u v) ht
  rw [cosine_value,total_mul _ _ h,Int.cast_mul,poly_mul _ _ _ h,Nat.cast_zero,
    wave_zero,map_one,mul_one] at hh
  have he := Complex.re_le_norm (poly u t * poly v t)
  rw [norm_mul] at he
  exact (sub_le_sub_left he _).trans ((div_le_iff₀ (half_pos ht)).mp hh)

private theorem primal_scalar {x M D U V r : ℝ} (hx : 0 ≤ x) (hm : x ≤ M) (hr : 0 ≤ r)
    (huv : D^2 - U*V ≤ r) :
    M^2*(D^2-U^2) + ((M*D)^2-(x*V)^2) - 2*M^2*r ≤ 2*D^2*M*(M-x) := by
  have hM : 0 ≤ M := hx.trans hm
  have h₁ := mul_le_mul_of_nonneg_left huv (mul_nonneg hM hx)
  have h₂ := mul_le_mul_of_nonneg_left hm (mul_nonneg hM hr)
  linarith only [sq_nonneg (M*U-x*V),h₁,h₂]

def majorCredit (b : ℤ) (y u w z : Vec) (t : ℝ) :=
  (total y:ℝ)^2 * cosine (correlate b u) u.length t +
    cosine (correlate b w) w.length t - 2*(total y:ℝ)^2 * cosine (omitZero z) 0 t

/-- U and V need only agree in mass. The proof does not assume that they
approximate a spectral factor or that any trigonometric polynomial is positive. -/
theorem primal_pointwise (ht : t ∈ Ioc 0 π) (hy : ‖poly y t‖ ≤ total y)
    (he : total v = total u)
    (huv : 2*(size u * size v) < b) (hyv : 2*(size y * size v) < b)
    (hw : multiply b y v = w) (hz : multiply b u v = z)
    (hu : 2*(size u * size u) < b) (hw' : 2*(size w * size w) < b) :
    majorCredit b y u w z t ≤ 2*(total u:ℝ)^2 * total y * massLoss y t := by
  have hr := mul_nonneg (cosine_nn (omitZero_nn z) 0 ht) (half_pos ht).le
  have ha := reciprocal_error huv ht
  rw [he,← sq,hz] at ha
  have hh := primal_scalar (norm_nonneg _) hy hr ha
  have hm : total w = total y * total u := by rw [← hw,total_mul _ _ hyv,he]
  have hn : ‖poly w t‖ = ‖poly y t‖ * ‖poly v t‖ := by rw [← hw,poly_mul _ _ _ hyv,norm_mul]
  rw [majorCredit,square_cosine hu,square_cosine hw',hn,hm,Int.cast_mul,massLoss,
    ← mul_div_assoc,← mul_div_assoc,← add_div,sub_le_iff_le_add,div_le_iff₀ (half_pos ht),
    add_mul,div_mul_cancel₀ _ (half_pos ht).ne']
  linarith only [hh]

end Histogram

end MathPapers.OneSidedSmoothing
