module

public import OneSidedSmoothing.RationalSeries
public import OneSidedSmoothing.LimitLaw

/-!
# Canonical rational histogram trials for the minimizing law
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial Finset

def winners (a : ℕ) :=
  (choices (6*a) a (units a)).filter fun l ↦
    ratGain (tails l) (depth a) = bestGain (6*a) a (units a) (depth a)

def winner (a : ℕ) : Vec :=
  if h : (winners a).Nonempty then (winners a).min' h else []

def widthMean (l : Vec) : ℚ :=
  (2*total (tails (tails l)) - (total (tails l):ℚ))/(2*total (tails l))

def shapeLaw (x : ℝ) (l : Vec) :=
  dilate (x/widthMean l) (mixUniform (grid l.length (probabilities l))
    (mean l.length (probabilities l)))

def rationalTrial (x : ℝ) (n : ℕ) := shapeLaw x (winner (2^n))

variable {a : ℕ} {l : Vec} {x : ℝ}

theorem winner_exists (ha : 0 < a) : (winners a).Nonempty := by
  have ha' : 0 < (a:ℝ) := by positivity
  obtain ⟨l,hl,hv,_⟩ := integer_approximation (K := units a) (N := 6*a) ha'
    (by simp) (by unfold units; positivity)
  have hh : (choices (6*a) a (units a)).Nonempty := ⟨l,mem_choices ha' hl hv⟩
  obtain ⟨y,hy,he⟩ := exists_mem_eq_sup' hh (fun y ↦ ratGain (tails y) (depth a))
  exact ⟨y,mem_filter.mpr ⟨hy,by rw [bestGain,dite_eq_left hh,he]⟩⟩

theorem winner_spec (ha : 0 < a) :
    allowed a (units a) (winner a) = true ∧
    ratGain (tails (winner a)) (depth a) = bestGain (6*a) a (units a) (depth a) := by
  have h : winner a ∈ winners a := by
    rw [winner,dite_eq_left (winner_exists ha)]
    exact min'_mem _ _
  obtain ⟨hl,he⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp hl).2,he⟩

theorem width_formula (hp : 0 < (total l:ℝ)) (hm : 0 < (total (tails l):ℝ)) :
    (widthMean l:ℝ) =
      second l.length (probabilities l) / (2*mean l.length (probabilities l)) := by
  have he := mean_tails l hp
  have hd : 0 < mean l.length (probabilities l) := pos_of_mul_pos_right (he.symm ▸ hm) hp.le
  rw [widthMean]
  push_cast
  rw [← second_tails l hp,← he]
  field_simp

theorem shapeLaw_spec (hx : 0 < x) (h : ∀ i ∈ l, 0 ≤ i) (hp : 0 < (total l:ℝ))
    (hm : 0 < (total (tails l):ℝ)) :
    (0:ℝ) < widthMean l ∧ LawAt (shapeLaw x l) x ∧ FiniteCost (shapeLaw x l) ∧
      J (shapeLaw x l) = log 4 + log (widthMean l) - trueGain (tails l) - log x := by
  have hc := probabilities_weights l h hp
  have he := mean_tails l hp
  have hd : 0 < mean l.length (probabilities l) := pos_of_mul_pos_right (he.symm ▸ hm) hp.le
  have hl := hc.law.mix_law hd (integrable_grid _)
  have hi := hc.law.mix_finite hd (integrable_grid _)
  have hs := hc.law.second_lower (integrable_grid _)
  rw [hc.second] at hl hs
  rw [← width_formula hp hm] at hl
  have hw : (0:ℝ) < widthMean l := by
    rw [width_formula hp hm]
    exact div_pos ((pow_pos hd 2).trans_le hs) (by positivity)
  have hh := hl.dilate (div_pos hx hw)
  rw [div_mul_cancel₀ _ hw.ne'] at hh
  obtain ⟨hf,hj⟩ := finiteCost_dilate_and_value (div_pos hx hw) hi
  refine ⟨hw,hh,hf,?_⟩
  have hg := hc.grid_value hd (widthMean l)
  rw [value] at hg
  rw [shapeLaw,hj,log_div hx.ne' hw.ne',trueGain,trueLoss_eq _ hm,integral_div,
    reduction_scaled _ hp,integral_const_mul,← he,mul_div_mul_left _ _ hp.ne']
  linarith

theorem shapeLaw_approx (hx : 0 < x) (ha : 0 < a) (hl : allowed a (units a) l = true) :
    LawAt (shapeLaw x l) x ∧ FiniteCost (shapeLaw x l) ∧
      J (shapeLaw x l) ≤ log 4 + log a - ratGain (tails l) (depth a) +
        1/(12*(a:ℝ)^2) - log x := by
  have ha' : 0 < (a:ℝ) := by positivity
  obtain ⟨hn,hm,hb⟩ := (allowed_iff ha').mp hl
  have hk : 0 < (units a:ℝ) := by unfold units; positivity
  have hp := total_pos hn (by rw [hm]; exact_mod_cast hk)
  have ht : 0 < (total (tails l):ℝ) := by rw [hm]; exact_mod_cast hk
  obtain ⟨hw,hu,hf,hj⟩ := shapeLaw_spec hx hn (by exact_mod_cast hp) ht
  have he : (widthMean l:ℝ) ≤ a+1/(12*(a:ℝ)) := by
    rw [widthMean]
    push_cast
    rw [hm,Int.cast_natCast,div_le_iff₀ (by positivity)]
    linarith
  have hc := log_le_sub_one_of_pos (div_pos hw ha')
  rw [log_div hw.ne' ha'.ne'] at hc
  have hg : (widthMean l:ℝ)/a-1 ≤ 1/(12*(a:ℝ)^2) := by
    refine le_trans (sub_le_sub (div_le_div_of_nonneg_right he ha'.le) (le_refl (1:ℝ))) ?_
    field_simp
    linarith
  refine ⟨hu,hf,?_⟩
  linarith only [hj,hc,hg,(gain_error l hn (by exact_mod_cast hp) ht (depth a)).1]

end Histogram

end MathPapers.OneSidedSmoothing
