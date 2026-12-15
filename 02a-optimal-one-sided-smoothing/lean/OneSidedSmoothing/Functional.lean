module

public import OneSidedSmoothing.GridValue
public import OneSidedSmoothing.IntegerPolynomial

/-!
# Integer vectors as finitely supported signed linear functionals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def dot : Vec → (ℕ → ℝ) → ℝ
  | [],_ => 0
  | x::l,f => x*f 0 + dot l (fun i ↦ f (i+1))

def size : Vec → ℤ
  | [] => 0
  | x::l => |x| + size l

def negative (l : Vec) : Vec := l.map (fun x ↦ max (-x) 0)

def total : Vec → ℤ
  | [] => 0
  | x::l => x + total l

variable (l k : Vec) (f g : ℕ → ℝ)

theorem size_nn : 0 ≤ size l := by
  induction l with
  | nil => simp [size]
  | cons x l ih => simp only [size]; positivity

theorem dot_add : dot l (fun i ↦ f i + g i) = dot l f + dot l g := by
  induction l generalizing f g with
  | nil => simp [dot]
  | cons x l ih =>
    rw [dot,dot,dot,ih (fun i ↦ f (i+1)) (fun i ↦ g (i+1))]
    ring

theorem dot_mul (r : ℝ) : dot l (fun i ↦ f i * r) = dot l f * r := by
  induction l generalizing f with
  | nil => simp [dot]
  | cons x l ih =>
    rw [dot,dot,ih (fun i ↦ f (i+1))]
    ring

theorem dot_sub : dot l (fun i ↦ f i - g i) = dot l f - dot l g := by
  simp only [sub_eq_add_neg,← mul_neg_one (g _)]
  rw [dot_add,dot_mul]
  ring

theorem dot_const (a : ℝ) : dot l (fun _ ↦ a) = total l * a := by
  induction l with
  | nil => simp [total,dot]
  | cons x l ih =>
    rw [dot,total,ih]
    push_cast
    ring

theorem dot_congr (h : ∀ i < l.length, f i = g i) : dot l f = dot l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [dot,dot,h 0 (by simp)]
    exact congrArg (_ + ·) (ih _ _ (fun i hi ↦ h (i+1) (by simpa)))

theorem dot_bound {a : ℝ} (h : ∀ i < l.length, |f i| ≤ a) :
    |dot l f| ≤ size l * a := by
  induction l generalizing f with
  | nil => simp [dot,size]
  | cons x l ih =>
    rw [dot,size,Int.cast_add,Int.cast_abs,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _ (fun i hi ↦ h (i+1) (by simpa))))
    rw [abs_mul]
    gcongr
    exact h 0 (by simp)

theorem dot_nn (hl : ∀ x ∈ l, 0 ≤ x) (h : ∀ i < l.length, 0 ≤ f i) : 0 ≤ dot l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [dot]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hl x (by simp)) (h 0 (by simp)))
      (ih _ (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) (fun i hi ↦ h (i+1) (by simpa)))

theorem dot_negative (h : ∀ i, 0 ≤ f i) : -dot l f ≤ dot (negative l) f := by
  induction l generalizing f with
  | nil => simp [dot,negative]
  | cons x l ih =>
    change -dot (x::l) f ≤ dot (max (-x) 0 :: negative l) f
    rw [dot,dot,neg_add,← neg_mul,← Int.cast_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (-x) 0) (h 0))
      (ih _ (fun i ↦ h _))

theorem negative_nn : ∀ x ∈ negative l, 0 ≤ x := by
  simp only [negative,List.mem_map]
  rintro _ ⟨x,_,rfl⟩
  exact le_max_right _ _

theorem dot_integral {u : ℕ → ℝ → ℝ} (h : ∀ i, IntegrableOn (u i) (Ioc 0 π)) :
    IntegrableOn (fun t ↦ dot l (fun i ↦ u i t)) (Ioc 0 π) ∧
     (∫ t in Ioc 0 π, dot l (fun i ↦ u i t)) = dot l (fun i ↦ ∫ t in Ioc 0 π, u i t) := by
  induction l generalizing u with
  | nil => simp [dot]
  | cons x l ih =>
    obtain ⟨hi,he⟩ := ih (u := fun i ↦ u (i+1)) (fun i ↦ h _)
    simp only [dot]
    refine ⟨((h 0).const_mul (x:ℝ)).add hi,?_⟩
    rw [integral_add ((h 0).const_mul _) hi,integral_const_mul,he]

theorem dot_plus : dot (plus l k) f = dot l f + dot k f := by
  induction l generalizing k f with
  | nil => simp [dot,plus]
  | cons x l ih =>
    cases k with
    | nil => simp [plus,dot]
    | cons y k =>
      rw [plus,dot,dot,dot,ih]
      push_cast
      ring

theorem dot_times (x : ℤ) : dot (times x l) f = x * dot l f := by
  induction l generalizing f with
  | nil => simp [dot,times]
  | cons y l ih =>
    change dot (x*y::times x l) f = _
    rw [dot,dot,ih]
    push_cast
    ring

theorem dot_product :
    dot (product l k) f = dot l (fun i ↦ dot k (fun j ↦ f (i+j))) := by
  induction l generalizing f with
  | nil => simp [dot,product]
  | cons x l ih =>
    rw [product,dot_plus,dot_times,dot,dot,ih]
    simp only [Int.cast_zero,zero_mul,zero_add,add_right_comm _ 1]

end Histogram

end MathPapers.OneSidedSmoothing
