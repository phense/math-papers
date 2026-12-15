module

public import OneSidedSmoothing.IntegerGrid

/-!
# Finite rational minimization with an analytic error at arbitrary resolution
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial Finset

def boxes (K : ℕ) : ℕ → Finset Vec
  | 0 => {[]}
  | n+1 => (range (K+1)).biUnion fun i ↦
    (boxes K n).image (fun l ↦ (i:ℤ)::l)

def choices (N a K : ℕ) := (boxes K N).filter (fun l ↦ allowed a K l = true)

def bestGain (N a K r : ℕ) : ℚ :=
  if h : (choices N a K).Nonempty then
    (choices N a K).sup' h (fun l ↦ ratGain (tails l) r) else 0

variable {N a K : ℕ} {l : Vec}

theorem mem_boxes (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ K) : l ∈ boxes K l.length := by
  induction l with
  | nil => simp [boxes]
  | cons x l ih =>
    have hx := h x (by simp)
    rw [List.length_cons,boxes,Finset.mem_biUnion]
    refine ⟨x.toNat,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr
      ⟨l,ih (fun y hy ↦ h y (by simp [hy])),?_⟩⟩
    simp [Int.toNat_of_nonneg hx.1]

theorem mem_choices (ha : 0 < (a:ℝ)) (hN : l.length = N) (hl : allowed a K l = true) :
    l ∈ choices N a K := by
  obtain ⟨hn,hm,_⟩ := (allowed_iff ha).mp hl
  refine mem_filter.mpr ⟨?_,hl⟩
  rw [← hN]
  exact mem_boxes fun x hx ↦ ⟨hn x hx,(le_total hn _ hx).trans ((total_le_tails hn).trans
    hm.le)⟩

theorem gain_choices (ha : 1 ≤ (a:ℝ)) (hK : 0 < (K:ℝ)) (hl : allowed a K l = true)
    (r : ℕ) :
    seriesValue - 1/(12*(a:ℝ)^2) ≤ log 4 + log a - ratGain (tails l) r ∧
    log 4 + log a - ratGain (tails l) r ≤ log 4 + log a - trueGain (tails l) +
      (central r:ℝ)*(4*a) := by
  obtain ⟨hn,hm,hb⟩ := (allowed_iff (by linarith : 0 < (a:ℝ))).mp hl
  have hp := total_pos hn (by rw [hm]; exact_mod_cast hK)
  have ht : 0 < (total (tails l):ℝ) := by rw [hm]; exact_mod_cast hK
  have he := gain_error _ hn (by exact_mod_cast hp) ht r
  have hh := gain_budget _ ha hn (by exact_mod_cast hp) ht (by rwa [hm,Int.cast_natCast])
  refine ⟨by linarith only [hh.1,he.1],?_⟩
  linarith only [he.2,mul_le_mul_of_nonneg_left hh.2 (central_pos r).le]

/-- The two sources of numerical error are a redistribution of length mass
to length one and an integral of a one-sided polynomial approximation. -/
theorem finite_bounds (ha : 1 ≤ (a:ℝ)) (hN : 6*(a:ℝ) ≤ N)
    (hK : 0 < (K:ℝ)) (r : ℕ) :
    seriesValue - 1/(12*(a:ℝ)^2) ≤ log 4 + log a - bestGain N a K r ∧
    log 4 + log a - bestGain N a K r ≤
      seriesValue + π*((N:ℝ)^3/K) + (central r:ℝ)*(4*a) := by
  have ha' : 0 < (a:ℝ) := by linarith
  obtain ⟨l,hn,hl,hh⟩ := integer_approximation ha' hN hK
  have hv := mem_choices ha' hn hl
  have hs : (choices N a K).Nonempty := ⟨l,hv⟩
  rw [bestGain,dite_eq_left hs]
  constructor
  · obtain ⟨u,hu,he⟩ := exists_mem_eq_sup' hs (fun l ↦ ratGain (tails l) r)
    rw [he]
    exact (gain_choices ha hK (mem_filter.mp hu).2 r).1
  · have hm := Rat.cast_mono (K := ℝ) (le_sup' (fun l ↦ ratGain (tails l) r) hv)
    exact (sub_le_sub_left hm _).trans ((gain_choices ha hK hl r).2.trans
      (add_le_add hh le_rfl))

end Histogram

end MathPapers.OneSidedSmoothing
