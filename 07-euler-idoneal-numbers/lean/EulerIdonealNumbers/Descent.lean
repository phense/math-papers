module

public import EulerIdonealNumbers.Forms
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.LinearCombination

/-!
# Reflection and descent

The first column identity of an improper automorphism controls square divisors
of the discriminant without using a formula for the change of order.
-/

public section

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields

namespace MathPapers.EulerIdonealNumbers

local instance (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

theorem Idoneal.reflection {n a b c : ℕ} (hi : Idoneal n) (ha : 0 < a)
    (he : a * c = n + b * b) (hg : a.gcd ((2*b).gcd c) = 1) :
    ∃ x y : ℤ, (a : ℤ) = a*x^2 + 2*b*y*x + c*y^2 ∧
      (a : ℤ) ∣ 2*b*x + c*y := by
  let f : TauCeti.BinaryQuadraticForm ℤ := ⟨a, ↑(2*b : ℕ), c⟩
  have hn := hi.1
  have : NeZero n := ⟨hn.ne'⟩
  have hd : f.discrim = -(↑(4*n : ℕ) : ℤ) := by
    simp only [f, discrim_def, discrim]
    have he' := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at he' ⊢
    linarith
  have hprim : f.IsPrimitive := by
    simpa only [isPrimitive_iff, content_def, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_natCast, f] using hg
  obtain ⟨g, hg'⟩ := (exists_eq_smul_reflected_iff_picClass_sq_eq_one
    (Or.inl (by omega)) (by omega) hd hprim (show 0 < f.a by exact Nat.cast_pos.mpr ha)).mpr
      ((idoneal_iff_pic n).mp hi _)
  have he₁ := congrArg TauCeti.BinaryQuadraticForm.a hg'
  have he₂ := congrArg TauCeti.BinaryQuadraticForm.b hg'
  simp only [smul_a, smul_b, reflected_a, reflected_b, reflected_c, f,
    Nat.cast_mul, Nat.cast_ofNat] at he₁ he₂
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  refine ⟨g 1 1, g 1 0, by linarith only [he₁], -g 0 1, ?_⟩
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination 2 * (g 0 1) * he₁ + (g 1 1) * he₂ -
    2 * ((b:ℤ) * g 1 1 + (c:ℤ) * g 1 0) * hdet


private theorem Idoneal.column {n a b c d : ℕ} (hi : Idoneal n) (ha : 0 < a)
    (he : a * c = n + b*b) (hg : a.gcd ((2*b).gcd c) = 1)
    (hn : ¬ a ∣ 2*b) (hd : d ∣ a) (hb : d ∣ 2*b) (hc : d.Coprime c) :
    ∃ x v : ℤ, v ≠ 0 ∧
      (a : ℤ)^2 = (a*x + b*(d*v))^2 + n*(d*v)^2 ∧
      (a : ℤ) ∣ 2*b*x + c*(d*v) := by
  obtain ⟨x,y,h,hl⟩ := hi.reflection ha he hg
  have hd' : (d : ℤ) ∣ c*y := by
    have h₀ : (d : ℤ) ∣ 2*b := by exact_mod_cast hb
    exact (dvd_add_right (dvd_mul_of_dvd_left h₀ x)).mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hl)
  obtain ⟨v,rfl⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd'
    (by simpa only [Int.gcd_natCast_natCast] using hc.gcd_eq_one)
  refine ⟨x,v,?_,?_,hl⟩
  · intro hv
    subst v
    simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] at h hl
    have hx : x^2 = 1 := mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0)
      (by rw [← h, mul_one])
    apply hn
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;> simpa using hl
  · have he' := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at he'
    linear_combination (a:ℤ)*h + ((d:ℤ)*v)^2*he'

private theorem Idoneal.size {n a b c d : ℕ} (hi : Idoneal n) (ha : 0 < a)
    (he : a * c = n + b*b) (hg : a.gcd ((2*b).gcd c) = 1)
    (hn : ¬ a ∣ 2*b) (hd : d ∣ a) (hb : d ∣ 2*b) (hc : d.Coprime c) :
    n * d^2 ≤ a^2 := by
  obtain ⟨x,v,hv,he',-⟩ := hi.column ha he hg hn hd hb hc
  have hv' : 1 ≤ v^2 := by have := sq_pos_of_ne_zero hv; omega
  have hl := mul_le_mul_of_nonneg_left hv' (show (0:ℤ) ≤ n * (d:ℤ)^2 by positivity)
  have := sq_nonneg ((a:ℤ)*x + b*(d*v))
  exact_mod_cast (show (n:ℤ)*d^2 ≤ (a:ℤ)^2 by linarith)

theorem Idoneal.div_four {m : ℕ} (hi : Idoneal (4*m)) : Idoneal m := by
  have hm := hi.1
  refine ⟨by omega, ?_⟩
  rintro a b c ⟨hb, ha, hc, he, hg⟩
  have hlt : a^2 < 4*m := by nlinarith
  by_cases ho : Odd a
  · have hga := Nat.coprime_two_right.mpr ho
    have hg' : a.gcd ((2*(2*b)).gcd (4*c)) = 1 := by
      have h' : a.Coprime (4 * (2*b).gcd c) :=
        (hga.pow_right 2).mul_right (show a.Coprime _ from hg)
      rw [← Nat.gcd_mul_left] at h'
      exact (h'.of_dvd_right (Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left (2*(2*b)) (4*c)) (show 2*(2*b) ∣ 4*(2*b) from ⟨2, by ring⟩))
        (Nat.gcd_dvd_right _ _))).gcd_eq_one
    have hl := hi.size (a := a) (b := 2*b) (c := 4*c) (d := 1) (by omega)
      (by linear_combination 4*he) hg'
      (fun h ↦ Nat.not_dvd_of_pos_of_lt (by omega) ha (hga.dvd_of_dvd_mul_left h))
      (one_dvd _) (one_dvd _) (Nat.coprime_one_left _)
    norm_num at hl
    omega
  · have h2 : 2 ∣ a := by rw [Nat.odd_iff] at ho; omega
    have hgc : (2:ℕ).Coprime c := by
      rw [Nat.coprime_two_left, Nat.odd_iff]
      by_contra hn
      have hh := Nat.dvd_gcd h2 (Nat.dvd_gcd (show 2 ∣ 2*b by omega)
        (show 2 ∣ c by omega))
      omega
    have h4 : (4:ℕ).Coprime c := hgc.pow_left 2
    have hg' : (4*a).gcd ((2*(2*b)).gcd c) = 1 := by
      rw [show 2*(2*b)=4*b by ring, ← Nat.gcd_assoc, Nat.gcd_mul_left]
      have hs : (a.gcd b).Coprime c := Nat.Coprime.of_dvd_left
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2))
        (show (a.gcd (2*b)).Coprime c by rw [← Nat.gcd_assoc] at hg; exact hg)
      exact (h4.mul_left hs).gcd_eq_one
    have hl := hi.size (a := 4*a) (b := 2*b) (c := c) (d := 4) (by omega)
      (by linear_combination 4*he) hg' (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      (by omega) (by omega) h4
    linarith


private theorem Idoneal.square_factor {p m u : ℕ} (hi : Idoneal (p*p*m))
    (hu : 0 < u) (hp : 2*u < p) (hc : p.Coprime (m + u*u)) : m ≤ 1 := by
  have hp0 : 0 < p := by omega
  have hl := hi.size (a := p*p) (b := p*u) (c := m+u*u) (d := p)
    (by positivity) (by ring) ((hc.mul_left hc).gcd_right _).gcd_eq_one
    (Nat.not_dvd_of_pos_of_lt (by positivity) (by nlinarith [Nat.mul_lt_mul_of_pos_left hp hp0]))
    (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hc
  apply le_of_mul_le_mul_left _ (show 0 < p^4 by positivity)
  linarith

private theorem not_square {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    ¬ Idoneal (p*p) := by
  intro hi
  have hc : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hl)
  obtain ⟨x,v,hv,he,hd⟩ := hi.column (a := p*p) (b := p*2) (c := 5) (d := p)
    (by positivity) (by ring) ((hc.mul_left hc).gcd_right _).gcd_eq_one
    (Nat.not_dvd_of_pos_of_lt (by positivity) (by nlinarith))
    (dvd_mul_right _ _) (by ring_nf; exact dvd_mul_right _ _) hc
  push_cast at he hd
  have h : (x+2*v)^2 + v^2 = 1 := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^4 ≠ 0)
    linear_combination -he
  have hv' : 1 ≤ v^2 := by have := sq_pos_of_ne_zero hv; omega
  have hx : x+2*v = 0 := by nlinarith [sq_nonneg (x+2*v)]
  have he' : v^2 = 1 := by rw [hx] at h; linarith
  obtain ⟨k,hk⟩ := hd
  have h3 : (p:ℤ) ∣ 3 := by
    refine ⟨-k*v, ?_⟩
    have H : (p:ℤ)*k = -3*v := by
      apply mul_left_cancel₀ (by positivity : (p:ℤ) ≠ 0)
      linear_combination -hk + 4*(p:ℤ)*hx
    linear_combination v*H - 3*he'
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p) (by exact_mod_cast h3)

private theorem not_nine {m : ℕ} (hm : 462 < 3*3*m) (hd : 3 ∣ m+1) :
    ¬ Idoneal (3*3*m) := by
  intro hi
  obtain ⟨b,c,hb,hc,he⟩ : ∃ b c : ℕ, (b = 3 ∨ b = 6) ∧ ¬3 ∣ c ∧
      27*c = 3*3*m + b*b := by
    by_cases h : 3 ∣ (m+1)/3
    · exact ⟨6, (m+4)/3, Or.inr rfl, by omega, by omega⟩
    · exact ⟨3, (m+1)/3, Or.inl rfl, h, by omega⟩
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr hc
  have h27 : (27:ℕ).Coprime c := h3.pow_left 3
  have := hi.size (by decide : 0 < 27) he (h27.gcd_right _).gcd_eq_one (by omega)
    (by decide : 3 ∣ 27) (by omega) h3
  omega

theorem Idoneal.squarefree {n : ℕ} (hi : Idoneal n) (hl : 462 < n) (h4 : ¬4 ∣ n) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  rintro p hp ⟨m, rfl⟩
  have hp' := hp
  have hp2 := hp'.two_le
  have hp3 : 3 ≤ p := by
    by_contra! h
    obtain rfl : p = 2 := by omega
    exact h4 (dvd_mul_right _ _)
  have hm : 1 < m := by
    by_contra! h
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp at hl
    · rw [mul_one] at hi hl
      exact not_square hp' (by nlinarith) hi
  by_cases h : p ∣ m + 1
  · by_cases he : p = 3
    · subst p
      exact not_nine hl h hi
    have hp5 : 4 < p := by have := hp'.eq_two_or_odd; omega
    have h' : ¬p ∣ m + 4 := by
      intro hd
      have hh := Nat.dvd_sub hd h
      rw [show m+4-(m+1)=3 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) hh
    exact hm.not_ge (hi.square_factor (by decide : 0 < 2) hp5
      (hp'.coprime_iff_not_dvd.mpr h'))
  exact hm.not_ge (hi.square_factor (by decide : 0 < 1) hp3 (hp'.coprime_iff_not_dvd.mpr h))


private theorem avoid_two_power {n a b c k : ℕ} (hi : Idoneal n) (ha : a = 2^k)
    (he : a*c = n + b*b) (hc : c % 2 = 1) (hb : 0 < b) (hl : 2*b < a) (hu : a^2 ≤ n) :
    False := by
  have h2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc)
  have hg : a.Coprime c := ha.symm ▸ h2.pow_left k
  apply hi.2 a b c
  refine ⟨hb,hl,?_,he,(hg.gcd_right _).gcd_eq_one⟩
  nlinarith

private theorem Idoneal.not_three {n : ℕ} (hi : Idoneal n) (hn : 64 < n) :
    n % 4 ≠ 3 := by
  intro h
  by_cases h8 : n % 8 = 3
  · exact avoid_two_power (c := (n+1)/4) (b := 1) hi (show 4 = 2^2 by decide)
      (by omega) (by omega) (by decide) (by decide) (by omega)
  by_cases h16 : n % 16 = 7
  · exact avoid_two_power (c := (n+1)/8) (b := 1) hi (show 8 = 2^3 by decide)
      (by omega) (by omega) (by decide) (by decide) (by omega)
  exact avoid_two_power (c := (n+9)/8) (b := 3) hi (show 8 = 2^3 by decide)
    (by omega) (by omega) (by decide) (by decide) (by omega)

private theorem Idoneal.half_even {m : ℕ} (hi : Idoneal (4*m)) (hm : 64 < m) : 2 ∣ m := by
  have h3 := hi.div_four.not_three hm
  by_contra hn
  exact avoid_two_power (c := (m+1)/2) (b := 2) hi (show 8 = 2^3 by decide)
    (by omega) (by omega) (by decide) (by decide) (by omega)

theorem Idoneal.reduce {n : ℕ} (hi : Idoneal n) (hn : 462 < n)
    (h4 : 4 ∣ n → 1848 < n) :
    ∃ m : ℕ, 462 < m ∧ Idoneal m ∧ Squarefree m ∧
      ((m % 4 = 1 ∧ n = m) ∨ (m % 4 = 2 ∧ (n = m ∨ n = 4*m))) := by
  by_cases hd : 4 ∣ n
  · specialize h4 hd
    obtain ⟨m,rfl⟩ := hd
    have hm := hi.div_four
    have he := hi.half_even (by omega)
    have hne : ¬4 ∣ m := by
      rintro ⟨k,rfl⟩
      have hk := hm.half_even (by omega)
      exact avoid_two_power (c := k+1) (b := 4) hi (show 16 = 2^4 by decide)
        (by omega) (by omega) (by decide) (by decide) (by omega)
    exact ⟨m,by omega,hm,hm.squarefree (by omega) hne,.inr ⟨by omega,.inr rfl⟩⟩
  have h3 := hi.not_three (by omega)
  exact ⟨n,hn,hi,hi.squarefree hn hd,by omega⟩

end MathPapers.EulerIdonealNumbers
