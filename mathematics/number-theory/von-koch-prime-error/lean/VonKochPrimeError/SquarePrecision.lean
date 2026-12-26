module

public import VonKochPrimeError.SquareWindow

/-!
# Precision of the three-square formula

The operator on three values has norm of order x after division by
x². Changing only the middle value proves the lower bound. This is a
statement about this formula with arbitrary data errors.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma spacing {t : ℝ} (ht : 1 ≤ t) :
    1/(t+1)^3 ≤ 1/t^2 - 1/(t+1)^2 ∧ 1/t^2 - 1/(t+1)^2 ≤ 3/t^3 := by
  have hp : 0 < t := by linarith
  constructor <;> field_simp <;> nlinarith [sq_nonneg t]

private lemma divided_bound {l m r A B C D E : ℝ}
    (hD : 0 < D) (h₁ : 1/D ≤ r-m) (h₂ : 1/D ≤ m-l)
    (ha : |A| ≤ E) (hb : |B| ≤ E) (hc : |C| ≤ E) :
    |divided l m r A B C| ≤ 4 * E * D^2 := by
  have hd : 0 < 1 / D := by positivity
  have h₃ : 1/D ≤ r-l := by linarith
  have he : 0 ≤ E := (abs_nonneg _).trans ha
  have hu {u v w : ℝ} (hx : |u| ≤ E) (hy : |v| ≤ E) (hw : 1/D ≤ w) :
      |(u-v)/w| ≤ 2*E*D := by
    rw [abs_div,abs_of_pos (hd.trans_le hw)]
    exact (div_le_div₀ (by positivity : 0 ≤ 2*E)
      ((abs_sub _ _).trans (by linarith : |u|+|v| ≤ 2*E)) hd hw).trans_eq (by field_simp)
  have hl := hu hc hb h₁
  have hr := hu hb ha h₂
  rw [divided,abs_div,abs_of_pos (hd.trans_le h₃)]
  refine (div_le_div₀ (by positivity : 0 ≤ 4*E*D) ((abs_sub _ _).trans ?_) hd h₃).trans_eq ?_
  · linarith
  · field_simp

lemma squareRead_sub (F G : ℕ → ℝ) (x : ℝ) :
    squareRead F x - squareRead G x = squareRead (fun n => F n - G n) x := by
  unfold squareRead squareTriple divided
  ring

/-- A pointwise condition number bound for arbitrary inputs. -/
theorem squareRead_upper {F : ℕ → ℝ} {x E : ℝ} (hx : 9 ≤ x)
    (h : ∀ i : ℕ, firstIndex x ≤ i → i ≤ firstIndex x + 2 → |F i| ≤ E) :
    |squareRead F x| ≤ 256 * E * x := by
  let n := firstIndex x
  have hx₀ : 0 < x := by linarith
  have hs : 3 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx₀.le]; linarith
  obtain ⟨_,hl,hu⟩ := firstIndex_bounds (by linarith : 1 ≤ x)
  have hn : 1 ≤ (n:ℝ) := by unfold n; linarith
  have hv : (n:ℝ)+2 ≤ 2*√x := by unfold n; linarith
  let D := (2*√x)^3
  have hD : 0 < D := by unfold D; positivity
  have h₁ : 1/D ≤ 1/(n:ℝ)^2 - 1/((n:ℝ)+1)^2 := by
    refine le_trans ?_ (spacing hn).1
    unfold D
    gcongr
    linarith
  have h₂ : 1/D ≤ 1/((n:ℝ)+1)^2 - 1/((n:ℝ)+2)^2 := by
    have hh := (spacing (show 1 ≤ (n:ℝ)+1 by linarith)).1
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] at hh
    refine le_trans ?_ hh
    unfold D
    gcongr
  have hg : |squareTriple F n| ≤ 4*E*D^2 :=
    divided_bound hD h₁ h₂ (h (n+2) (by unfold n; omega) le_rfl)
      (h (n+1) (by unfold n; omega) (by unfold n; omega)) (h n le_rfl (by unfold n; omega))
  rw [squareRead,abs_div,abs_of_pos (by positivity : 0 < x^2),div_le_iff₀ (by positivity)]
  refine hg.trans_eq ?_
  unfold D
  rw [show ((2*√x)^3)^2 = 64*((√x)^2)^3 by ring,sq_sqrt hx₀.le]
  ring

private lemma middle_exact {l m r : ℝ} (hl : l < m) (hr : m < r) (E : ℝ) :
    divided l m r 0 E 0 = -E / ((r-m)*(m-l)) := by
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  unfold divided
  field_simp
  ring

/-- A perturbation confined to the middle square achieves the same
power of x as the upper bound. -/
theorem squareRead_lower {F : ℕ → ℝ} {x : ℝ} (hx : 9 ≤ x)
    (hl : F (firstIndex x) = 0) (hr : F (firstIndex x+2) = 0) :
    |F (firstIndex x+1)| * x / 9 ≤ |squareRead F x| := by
  let n := firstIndex x
  have hx₀ : 0 < x := by linarith
  have hs : 3 ≤ √x := by rw [Real.le_sqrt (by norm_num) hx₀.le]; linarith
  obtain ⟨_,hn',_⟩ := firstIndex_bounds (by linarith : 1 ≤ x)
  have hn : 1 ≤ (n:ℝ) := by unfold n; linarith
  let p := 1/(n:ℝ)^2 - 1/((n:ℝ)+1)^2
  let r := 1/((n:ℝ)+1)^2 - 1/((n:ℝ)+2)^2
  have h₁ := spacing hn
  have h₂ := spacing (show 1 ≤ (n:ℝ)+1 by linarith)
  rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] at h₂
  have hp : 0 < p := (by positivity : 0 < 1/((n:ℝ)+1)^3).trans_le h₁.1
  have hu : 0 < r := (by positivity : 0 < 1/((n:ℝ)+2)^3).trans_le h₂.1
  have hb : p*r ≤ 9/x^3 := by
    have hm : 3/((n:ℝ)+1)^3 ≤ 3/(n:ℝ)^3 := by gcongr; linarith
    have h₃ : 3/(n:ℝ)^3 ≤ 3/(√x)^3 := by gcongr
    refine (mul_le_mul (h₁.2.trans h₃) (h₂.2.trans (hm.trans h₃)) hu.le (by positivity)).trans_eq ?_
    rw [div_mul_div_comm,show (√x)^3 * (√x)^3 = ((√x)^2)^3 by ring,sq_sqrt hx₀.le]
    norm_num
  rw [squareRead,squareTriple,hl,hr,middle_exact (sub_pos.mp hu) (sub_pos.mp hp),
    abs_div,abs_of_pos (by positivity : 0 < x^2),abs_div,abs_neg,abs_of_pos (mul_pos hp hu)]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hp hu) hb) (sq_nonneg x))
  exact le_of_eq (by field_simp)

/-- The window values themselves may be perturbed by M/n³. The
formulas below never use the entry at zero. -/
def Accurate (q M : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → |F n - squareValues q n| ≤ M / (n:ℝ)^3

theorem exact_data (q : ℝ) : Accurate q 0 (squareValues q) := by
  intro n _
  simp

theorem data_error {q M x : ℝ} {F : ℕ → ℝ} (hM : 0 ≤ M) (h : Accurate q M F)
    (hx : 9 ≤ x) :
    |squareRead F x - squareRead (squareValues q) x| ≤ 256*M/√x := by
  have hx₀ : 0 < x := by linarith
  obtain ⟨hp,hl,_⟩ := firstIndex_bounds (by linarith : 1 ≤ x)
  rw [squareRead_sub]
  refine (squareRead_upper (E := M/(√x)^3) hx ?_).trans_eq ?_
  · intro i hi _
    have hi' : (firstIndex x:ℝ) ≤ i := by exact_mod_cast hi
    have hi₀ : 0 < i := by exact_mod_cast hp.trans_le hi'
    exact (h i hi₀).trans (by gcongr; exact hl.trans hi')
  · have := sqrt_pos_of_pos hx₀
    field_simp
    rw [sq_sqrt hx₀.le]

/-- A common error bound for all real dilations and all admissible
sequences. No hypothesis on zeros is used here. -/
theorem accurate_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {q M : ℝ} {F : ℕ → ℝ}, 1 < q → 0 ≤ M → Accurate q M F →
      ∀ {x : ℝ}, 9 ≤ x → q ≤ x →
      |squareRead F x - difference q bias x| ≤ (B*(1+√q)+256*M)/√x := by
  obtain ⟨B,hB,h⟩ := square_bound
  refine ⟨B,hB,fun {q M F} hq hM hF {x} hx hu => ?_⟩
  refine (abs_sub_le _ (squareRead (squareValues q) x) _).trans ?_
  exact (add_le_add (data_error hM hF hx) (h q x hq hu)).trans_eq (by ring)

end
end MathPapers.VonKochPrimeError.Single
