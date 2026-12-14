module

public import VonKochPrimeError.Divided
public import VonKochPrimeError.ShortMoments
public import VonKochPrimeError.MomentError

/-!
# Three consecutive squares suffice

Sample a single fixed prime window only at positive integer squares.
The scaled second difference in reciprocal coordinates agrees with
the dilation difference of the prime bias up to O(1/√x). Here q may
be any real number strictly greater than one.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def squareValues (q : ℝ) (n : ℕ) : ℝ := primeSum q ((n:ℝ)^2)

def squareTriple (F : ℕ → ℝ) (n : ℕ) : ℝ :=
  divided (1/((n:ℝ)+2)^2) (1/((n:ℝ)+1)^2) (1/(n:ℝ)^2)
    (F (n+2)) (F (n+1)) (F n)

def firstIndex (x : ℝ) : ℕ := ⌊√x⌋₊+1

def squareRead (F : ℕ → ℝ) (x : ℝ) : ℝ := squareTriple F (firstIndex x) / x^2

lemma firstIndex_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 < (firstIndex x:ℝ) ∧ √x ≤ (firstIndex x:ℝ) ∧ (firstIndex x:ℝ) ≤ √x+1 := by
  have hh : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  unfold firstIndex
  push_cast
  exact ⟨by linarith [Nat.lt_floor_add_one (√x)],(Nat.lt_floor_add_one _).le,
    add_le_add_left (Nat.floor_le (sqrt_nonneg _)) _⟩

lemma squareTriple_eq (q : ℝ) (n : ℕ) :
    squareTriple (squareValues q) n =
      triple (primeSum q) ((n:ℝ)^2) (((n:ℝ)+1)^2) (((n:ℝ)+2)^2) := by
  simp only [squareTriple,squareValues,triple,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

lemma square_nodes {x : ℝ} (hx : 1 ≤ x) :
    let n := (firstIndex x:ℝ)
    x ≤ n^2 ∧ n^2 < (n+1)^2 ∧ (n+1)^2 < (n+2)^2 ∧ (n+2)^2 ≤ x+15*√x := by
  obtain ⟨hn,hl,hr⟩ := firstIndex_bounds hx
  have hh : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hg := sq_sqrt (show 0 ≤ x by linarith)
  refine ⟨by nlinarith,by nlinarith,by nlinarith,?_⟩
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (firstIndex x:ℝ)+2)
    (show (firstIndex x:ℝ)+2 ≤ √x+3 by linarith) 2
  nlinarith

private lemma scaled_end {q x c : ℝ} (hq : 1 < q) (hx : q ≤ x)
    (hc : c ≤ x+15*√x) : c/q ≤ x/q+15*√(x/q) := by
  have hq₀ : 0 < q := by linarith
  have hx₀ : 0 < x := by linarith
  have hs : √q ≤ q := (sqrt_le_left hq₀.le).mpr (by nlinarith)
  have he : √x/q ≤ √(x/q) := by
    rw [Real.sqrt_div hx₀.le]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) hs
  calc
    _ ≤ (x+15*√x)/q := div_le_div_of_nonneg_right hc hq₀.le
    _ = x/q+15*(√x/q) := by ring
    _ ≤ _ := by linarith

/-- A common bound for every triple in the given short interval.
Only the factor 1+√q depends on the dilation. -/
theorem short_triple :
    ∃ B : ℝ, 0 < B ∧ ∀ q x a b c : ℝ, 1 < q → q ≤ x → x ≤ a → a < b → b < c →
      c ≤ x + 15*√x →
      |triple (primeSum q) a b c / x^2 - difference q bias x| ≤ B*(1+√q)/√x := by
  obtain ⟨B,hB,h⟩ := short_moment
  refine ⟨B,hB,fun q x a b c hq hx ha hab hbc hc => ?_⟩
  have hx₁ := hq.le.trans hx
  have hq₀ : 0 < q := by linarith
  have hx₀ : 0 < x := by linarith
  have ha₀ : 0 < a := hx₀.trans_le ha
  have hx' := (one_le_div hq₀).mpr hx
  have ha' := div_le_div_of_nonneg_right ha hq₀.le
  have hab' := div_lt_div_of_pos_right hab hq₀
  have hbc' := div_lt_div_of_pos_right hbc hq₀
  have hl := triple_sandwich ha₀ hab hbc
  have hr := triple_sandwich (div_pos ha₀ hq₀) hab' hbc'
  have hu := h x c hx₁ (ha.trans (hab.trans hbc).le) hc
  have hv := h (x/q) (c/q) hx' (ha'.trans (hab'.trans hbc').le) (scaled_end hq hx hc)
  have h₁ : 0 ≤ triple baseSum a b c - moment x :=
    sub_nonneg.mpr ((moment_mono ha).trans hl.1)
  have h₂ : triple baseSum a b c - moment x ≤ B*(x*√x) := by linarith [hl.2]
  let T := triple baseSum (a/q) (b/q) (c/q)
  have h₃ : 0 ≤ q^2 * (T - moment (x/q)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((moment_mono ha').trans hr.1))
  have h₄ : q^2 * (T - moment (x/q)) ≤ B*√q*(x*√x) := by
    refine (mul_le_mul_of_nonneg_left (le_trans (sub_le_sub hr.2 (le_refl _)) hv)
      (sq_nonneg q)).trans_eq ?_
    have hs := sqrt_pos_of_pos hq₀
    rw [Real.sqrt_div hx₀.le]
    field_simp
    rw [sq_sqrt hq₀.le]
  have he : difference q bias x = (moment x - q^2 * moment (x/q))/x^2 := by
    rw [difference,bias,bias]
    field_simp
    ring
  have hm : B*(1+√q)/√x * x^2 = B*(x*√x) + B*√q*(x*√x) := by
    have hs := sqrt_pos_of_pos hx₀
    field_simp
    ring_nf
    rw [sq_sqrt hx₀.le]
  rw [triple_primeSum hq ha₀ hab hbc,he,← sub_div,abs_div,abs_of_nonneg (sq_nonneg x),
    div_le_iff₀ (by positivity),hm,abs_le]
  unfold T at h₃ h₄
  constructor <;> linarith

theorem square_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ q x : ℝ, 1 < q → q ≤ x →
      |squareRead (squareValues q) x - difference q bias x| ≤ B*(1+√q)/√x := by
  obtain ⟨B,hB,h⟩ := short_triple
  refine ⟨B,hB,fun q x hq hx => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := square_nodes (hq.le.trans hx)
  rw [squareRead,squareTriple_eq]
  exact h q x _ _ _ hq hx h₁ h₂ h₃ h₄

end
end MathPapers.VonKochPrimeError.Single
