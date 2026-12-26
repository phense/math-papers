module

public import OneSidedSmoothing.ResponseConcentration
public import OneSidedSmoothing.SineTest

/-!
# Strict positivity of the response coefficient
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p f : ℝ → ℝ} {a : ℝ}

theorem forcing_exceeds (hp : Best p) (hf : MemLp f 2) :
    ∃ v, Direction v ∧ ell p v < ∫ x, f x * v x := by
  obtain ⟨v,hv,ha⟩ := positive_area
  have hn : -π/2*sineArea v < 0 := mul_neg_of_neg_of_pos (by linarith [pi_pos])
    (lt_of_lt_of_le (by norm_num) ha)
  have he := (singular_limit hp hv).eventually_lt (weak_compress hf hv.toBoth) hn
  obtain ⟨d,hd,hh⟩ := (small_cells.and he).exists
  exact ⟨_,hv.compress hd.1 (by linarith [hd.2]),lt_of_mul_lt_mul_left hh hd.1.le⟩

theorem coefficient_pos : 0 < coefficient := by
  obtain ⟨p,hp⟩ := exists_best
  obtain ⟨v,hv,he⟩ := forcing_exceeds hp (show MemLp (0:ℝ → ℝ) 2 from MemLp.zero)
  have hl : ell p v < 0 := by simpa using he
  exact coefficient_pos_of_forcing hp hv hl.ne

end Response

end MathPapers.OneSidedSmoothing
