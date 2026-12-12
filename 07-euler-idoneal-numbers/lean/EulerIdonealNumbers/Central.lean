module

import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial lower bound for the contribution of ramified ideals

The argument of the polynomial is one quarter of a signed sum of logarithms.
The analytic application in the paper uses the Jacobi transformation to bound
the contribution from below by 1 + 2 exp(z) (z - 1) when z is nonnegative.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real Set

noncomputable section

def poly (x : ℝ) : ℝ :=
  x ^ 2 + 2 / 3 * x ^ 3 + 1 / 4 * x ^ 4 + 1 / 15 * x ^ 5 + 1 / 72 * x ^ 6 + (-1)

/-- Reserve 3/800 per divisor for the change in the polar term at s = 53/100. -/
def margin : ℝ := 3/800

def kernel (x : ℝ) : ℝ := poly (max x 0) - margin

theorem kernel_le_exp {x : ℝ} (hx : 0 ≤ x) :
    kernel x + margin ≤ 1 + 2 * exp x * (x - 1) := by
  let f (z : ℝ) := 1 + 2 * exp z * (z - 1) - poly z
  let d (z : ℝ) := 2 * z * (exp z - (1 + z + z^2/2 + z^3/6 + z^4/24))
  have hd (z : ℝ) : HasDerivAt f (d z) z := by
    have I := hasDerivAt_id' z
    have H := ((((I.pow 2).add ((I.pow 3).const_mul (2/3))).add
      ((I.pow 4).const_mul (1/4))).add ((I.pow 5).const_mul (1/15))).add
        ((I.pow 6).const_mul (1/72))
    convert (((((Real.hasDerivAt_exp z).const_mul 2).mul (I.sub_const 1)).const_add 1).sub
      (H.add_const (-1))) using 1
    · rfl
    unfold d
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).hasDerivWithinAt)
    intro z hz
    have h : 0 ≤ z := interior_subset hz
    apply mul_nonneg (by positivity)
    have ht := Real.sum_le_exp_of_nonneg h 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hh := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx hx
  norm_num [f, poly] at hh
  rw [kernel, max_eq_left hx, poly]
  linarith

theorem convex_kernel : ConvexOn ℝ univ kernel := by
  have h : ConvexOn ℝ univ (fun x : ℝ ↦ max x 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have p := h.pow (fun x _ ↦ le_max_right x 0)
  change ConvexOn ℝ univ (fun x ↦ poly (max x 0) + (-margin))
  apply ConvexOn.add_const
  exact (((((p 2).add ((p 3).smul (show (0 : ℝ) ≤ 2/3 by norm_num))).add
    ((p 4).smul (show (0 : ℝ) ≤ 1/4 by norm_num))).add
    ((p 5).smul (show (0 : ℝ) ≤ 1/15 by norm_num))).add
    ((p 6).smul (show (0 : ℝ) ≤ 1/72 by norm_num))).add_const (-1)

theorem mono_kernel : Monotone kernel := by
  intro x y h
  have h' := max_le_max_left (0 : ℝ) h
  unfold kernel poly
  rw [max_comm x, max_comm y]
  gcongr

/-- Sum over all sign choices, including multiplicity when a coordinate is zero. -/
def signs (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => f t
  | x :: xs, t => signs f xs (t + x) + signs f xs (t - x)

variable {f : ℝ → ℝ}

theorem convex_signs (hf : ConvexOn ℝ univ f) (xs : List ℝ) :
    ConvexOn ℝ univ (signs f xs) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih =>
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    have h (s : ℝ) := ih.2 (mem_univ (u + s)) (mem_univ (v + s)) ha hb hab
    have h' (s : ℝ) := ih.2 (mem_univ (u - s)) (mem_univ (v - s)) ha hb hab
    simp only [smul_eq_mul] at h h' ⊢
    rw [signs, signs, signs,
      show a*u+b*v+x = a*(u+x)+b*(v+x) by linear_combination -x * hab,
      show a*u+b*v-x = a*(u-x)+b*(v-x) by linear_combination x * hab]
    linarith only [h x, h' x]

theorem spread (hf : ConvexOn ℝ univ f) (t : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    f (t + a) + f (t - a) ≤ f (t + b) + f (t - b) := by
  rcases hb.eq_or_lt with rfl | hl
  · exact le_rfl
  have hb' : 0 < b := ha.trans_lt hl
  let u := (b + a) / (2*b)
  let v := (b - a) / (2*b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; exact div_nonneg (by linarith) (by positivity)
  have huv : u + v = 1 := by unfold u v; field_simp; ring
  have h := hf.2 (mem_univ (t + b)) (mem_univ (t - b)) hu hv huv
  have h' := hf.2 (mem_univ (t - b)) (mem_univ (t + b)) hu hv huv
  simp only [smul_eq_mul] at h h'
  rw [show u*(t+b)+v*(t-b) = t+a by unfold u v; field_simp; ring] at h
  rw [show u*(t-b)+v*(t+b) = t-a by unfold u v; field_simp; ring] at h'
  linarith only [h, h', congrArg (fun z => z * (f (t+b) + f (t-b))) huv]


theorem signs_mono (hf : Monotone f) (xs : List ℝ) : Monotone (signs f xs) := by
  induction xs with
  | nil => exact hf
  | cons a xs ih =>
    intro x y h
    exact add_le_add (ih (add_le_add_left h a)) (ih (sub_le_sub_right h a))

theorem signs_le {xs ys : List ℝ} (h : List.Forall₂ (fun a b ↦ 0 ≤ a ∧ a ≤ b) xs ys)
    (t : ℝ) : signs kernel xs t ≤ signs kernel ys t := by
  induction h generalizing t with
  | nil => exact le_rfl
  | @cons x y xs ys h _ ih =>
    exact (spread (convex_signs convex_kernel xs) t h.1 h.2).trans
      (add_le_add (ih _) (ih _))

theorem signs_append_pos {xs : List ℝ} {t : ℝ} (h : 0 < signs kernel xs t) (ys : List ℝ) :
    0 < signs kernel (xs ++ ys) t := by
  have swap (a : ℝ) (l : List ℝ) (z : ℝ) :
      signs kernel (l ++ [a]) z = signs kernel l (z + a) + signs kernel l (z - a) := by
    induction l generalizing z with
    | nil => rfl
    | cons b l ih =>
      simp only [List.cons_append, signs, ih]
      rw [show z+b+a=z+a+b by ring, show z-b+a=z+a-b by ring,
        show z+b-a=z-a+b by ring, show z-b-a=z-a-b by ring]
      ring
  induction ys using List.reverseRecOn with
  | nil => simpa
  | append_singleton ys a ih =>
    rw [← List.append_assoc, swap]
    have hm := (convex_signs convex_kernel (xs ++ ys)).2 (mem_univ (t+a)) (mem_univ (t-a))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hm
    rw [show 1/2*(t+a)+1/2*(t-a)=t by ring] at hm
    linarith

private theorem mean_two (hf : ConvexOn ℝ univ f) (x y : ℝ) :
    2 * f ((x+y)/2) ≤ f x + f y := by
  have h := hf.2 (mem_univ x) (mem_univ y) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x+1/2*y=(x+y)/2 by ring] at h
  linarith

private theorem mean_three (hf : ConvexOn ℝ univ f) (x y z : ℝ) :
    3 * f ((x+y+z)/3) ≤ f x + f y + f z := by
  have h := hf.2 (mem_univ ((x+y)/2)) (mem_univ z) (show (0:ℝ) ≤ 2/3 by norm_num)
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 2/3*((x+y)/2)+1/3*z=(x+y+z)/3 by ring] at h
  linarith [mean_two hf x y]

theorem balance_two (a b t : ℝ) :
    signs kernel [(a+b)/2,(a+b)/2] t ≤ signs kernel [a,b] t := by
  have h := mean_two convex_kernel (t+a-b) (t-a+b)
  simp only [signs]
  ring_nf at h ⊢
  linarith only [h]

theorem balance_three (a b c t : ℝ) :
    signs kernel [(a+b+c)/3,(a+b+c)/3,(a+b+c)/3] t ≤ signs kernel [a,b,c] t := by
  have h := mean_three convex_kernel (t+a+b-c) (t+a-b+c) (t-a+b+c)
  have k := mean_three convex_kernel (t+a-b-c) (t-a+b-c) (t-a-b+c)
  simp only [signs]
  ring_nf at h k ⊢
  linarith only [h,k]

/-- Integer evaluation in units of 1/4000, clearing a common denominator. -/
def scaled (x : ℤ) : ℝ := x / 4000

def evalPoly (x : ℤ) : ℤ :=
  let z := max x 0
  360 * z^2 * 4000^4 + 240 * z^3 * 4000^3 + 90 * z^4 * 4000^2 +
    24 * z^5 * 4000 + 5 * z^6 - 1445400 * 4000^5

def evalSigns : List ℤ → ℤ → ℤ
  | [], t => evalPoly t
  | x :: xs, t => evalSigns xs (t+x) + evalSigns xs (t-x)

theorem evalSigns_eq (xs : List ℤ) (t : ℤ) :
    (evalSigns xs t : ℝ) = 360 * 4000^6 * signs kernel (xs.map scaled) (scaled t) := by
  induction xs generalizing t with
  | nil =>
    simp only [evalSigns, evalPoly, signs, List.map_nil, kernel, poly, margin, scaled]
    push_cast
    have hm := max_div_div_right (by norm_num : (0:ℝ) ≤ 4000) (t : ℝ) 0
    rw [zero_div] at hm
    rw [hm]
    ring
  | cons x xs ih =>
    rw [evalSigns, Int.cast_add, ih, ih, List.map_cons, signs]
    rw [show scaled (t+x)=scaled t+scaled x by simp [scaled,add_div],
        show scaled (t-x)=scaled t-scaled x by simp [scaled,sub_div], mul_add]


end
end MathPapers.EulerIdonealNumbers.Central
