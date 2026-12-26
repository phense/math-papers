-- SPDX-License-Identifier: CC-BY-4.0
module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Equiv.Basic
public section

/-! Composition and reflection certificates for odd hyperelliptic models. -/
namespace GeometricJacobians
variable {R : Type*} [CommRing R]

/-- Three exact equations replace interpolation at individual roots. -/
def Contact (a b c h v w l : R) : Prop :=
  ∃ i j k : R, l - v = a*i ∧ l - w = b*j ∧ h - c*l = a*b*k

variable {a b c d h v w l f s t r m n : R}

theorem construct (bez : s*a + t*b + r*c = 1)
    (left : h - c*v = a*m) (right : h - c*w = b*n) :
    Contact a b c h v w (s*a*w + t*b*v + r*h) := by
  refine ⟨s*(w-v)+r*m, t*(v-w)+r*n, s*n+t*m, ?_, ?_, ?_⟩
  · linear_combination v * bez + r * left
  · linear_combination w * bez + r * right
  · linear_combination -h * bez + s*a * right + t*b * left

theorem unique_mod (bez : s*a + t*b + r*c = 1)
    (sol : Contact a b c h v w l) :
    a*b ∣ l - (s*a*w + t*b*v + r*h) := by
  obtain ⟨i,j,k,hi,hj,hk⟩ := sol
  exact ⟨s*j+t*i-r*k, by
    linear_combination -l * bez + s*a * hj + t*b * hi - r * hk⟩

theorem shift (sol : Contact a b c h v w l) (q : R) :
    Contact a b c h v w (l + a*b*q) := by
  obtain ⟨i,j,k,hi,hj,hk⟩ := sol
  refine ⟨i+b*q,j+a*q,k-c*q,?_,?_,?_⟩
  · linear_combination hi
  · linear_combination hj
  · linear_combination hk

theorem norm_factor (sum : d*c = v+w) (prod : d*h = f+v*w)
    (sol : Contact a b c h v w l) : a*b ∣ f-l^2 := by
  obtain ⟨i,j,k,hi,hj,hk⟩ := sol
  exact ⟨d*k-i*j, by
    linear_combination l * sum - prod + d * hk - (l-w) * hi - a*i * hj⟩

theorem reflect {u z q : R} (fac : f-l^2 = u*z) :
    f-(-l+z*q)^2 = z*(u+2*l*q-z*q^2) := by
  linear_combination fac

theorem degree_four (k : ℕ) (hk : k ≤ 3) :
    max 5 (2*k) - 4 = if k = 3 then 2 else 1 := by split <;> omega

theorem descent (g e k : ℕ) (he : g < e) (hk : k < e) :
    max (2*g+1) (2*k) - e < e := by omega

theorem contact_iff (bez : s*a + t*b + r*c = 1)
    (left : h - c*v = a*m) (right : h - c*w = b*n) :
    Contact a b c h v w l ↔ a*b ∣ l - (s*a*w + t*b*v + r*h) := by
  refine ⟨unique_mod bez, ?_⟩
  rintro ⟨q,hq⟩
  rw [sub_eq_iff_eq_add.mp hq, add_comm]
  exact shift (construct bez left right) q

theorem cancel_eq [IsDomain R] (nz : d ≠ 0) (sum : d*c = v+w)
    (prod : d*h = f+v*w) (input : f-v^2 = d*a*m) :
    h - c*v = a*m := by
  apply mul_left_cancel₀ nz
  linear_combination prod - v * sum + input

/-- Each new Boolean is read as the next low bit of a growing prefix. -/
def step {G : Type*} [AddCommMonoid G] (x z : G) (bit : Bool) :=
  if bit then z + z + x else z + z

theorem bit_step {G : Type*} [AddCommMonoid G] (x : G) (k : ℕ) (b : Bool) :
    step x (k • x) b = (k+k+b.toNat) • x := by
  cases b <;> simp [step, add_nsmul]

end GeometricJacobians

namespace GeometricJacobians
variable {G : Type*} [AddCommGroup G]

/-- Pointwise inclusion-exclusion for a fixed sum. -/
theorem fibre_indicator (small : G → Prop) [DecidablePred small] (x z : G) :
    (if ¬small x ∧ ¬small (z-x) then (1:ℤ) else 0) +
    (if small x then 1 else 0) + (if small (z-x) then 1 else 0) =
    1 + (if small x ∧ small (z-x) then 1 else 0) := by
  by_cases a : small x <;> by_cases b : small (z-x) <;> simp [a,b]

end GeometricJacobians

namespace GeometricJacobians
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem fibre_count (small : G → Prop) [DecidablePred small] (z : G) :
    (∑ x : G, if ¬small x ∧ ¬small (z-x) then (1:ℤ) else 0) +
    2 * (∑ x : G, if small x then (1:ℤ) else 0) =
    (Fintype.card G : ℤ) +
    (∑ x : G, if small x ∧ small (z-x) then (1:ℤ) else 0) := by
  let e : G ≃ G := ⟨fun x => z-x, fun x => z-x,
    fun x => sub_sub_cancel z x, fun x => sub_sub_cancel z x⟩
  have perm : (∑ x : G, if small (z-x) then (1:ℤ) else 0) =
      ∑ x : G, if small x then (1:ℤ) else 0 :=
    Equiv.sum_comp e (fun x => if small x then (1:ℤ) else 0)
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun x _ => fibre_indicator small x z)
  simp only [Finset.sum_add_distrib, perm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at eq
  linear_combination eq

end GeometricJacobians

namespace GeometricJacobians
variable {G : Type*} [AddCommMonoid G]

theorem scan (x : G) (bits : List Bool) (k : ℕ) :
    bits.foldl (step x) (k • x) =
      (bits.foldl (fun t b => t+t+b.toNat) k) • x := by
  induction bits generalizing k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, bit_step]
    exact ih _

/-- The signer records a quotient when reducing the response. -/
theorem licence_equation (x : G) (s k e a q n : ℕ)
    (period : n • x = 0) (response : k + e*a = s + q*n) :
    s • x = k • x + e • (a • x) := by
  have act (i j : ℕ) : (i*j) • x = i • (j • x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, add_nsmul, ih, succ_nsmul]
  rw [← act e a, ← add_nsmul, response, add_nsmul, act q n, period]
  simp

end GeometricJacobians

namespace GeometricJacobians
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The only geometric premise is the exclusion of a sum of two
nonzero small elements landing at the chosen small nonzero output. -/
theorem point_fibre (small : G → Prop) [DecidablePred small]
    (z : G) (hz : z ≠ 0) (zero_mem : small 0) (point : small z)
    (exclude : ∀ a b, small a → small b → a + b = z → a = 0 ∨ b = 0) :
    (∑ x : G, if ¬small x ∧ ¬small (z-x) then (1:ℤ) else 0) +
    2 * (∑ x : G, if small x then (1:ℤ) else 0) =
    (Fintype.card G : ℤ) + 2 := by
  classical
  rw [fibre_count]
  have two (x : G) :
      (if small x ∧ small (z-x) then (1:ℤ) else 0) =
      (if x = 0 then (1:ℤ) else 0) + (if x = z then (1:ℤ) else 0) := by
    by_cases h : x = 0
    · subst x
      simp [zero_mem, point, Ne.symm hz]
    by_cases e : x = z
    · subst x
      simp [zero_mem, point, hz]
    have no : ¬(small x ∧ small (z-x)) := by
      rintro ⟨a,b⟩
      have hh := exclude x (z-x) a b (by rw [add_comm, sub_add_cancel])
      exact e (sub_eq_zero.mp (hh.resolve_left h)).symm
    simp [no, h, e]
  simp_rw [two]
  simp [Finset.sum_add_distrib]

end GeometricJacobians
