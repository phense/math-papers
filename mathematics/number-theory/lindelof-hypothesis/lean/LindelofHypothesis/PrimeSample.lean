module

public import LindelofHypothesis.RationalPrimeSeries

/-! # Logarithmic test functions and truncated prime sums -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

/-- Nonnegative tests with Lipschitz constant at most one whose translates
by a period have total mass at most one, in the sense of finite subsums. -/
structure LogWindow (period : ℝ) (W : ℝ → ℝ) : Prop where
  nonneg (x : ℝ) : 0 ≤ W x
  lip (x y : ℝ) : W x ≤ W y + |x-y|
  periodize (x : ℝ) (s : Finset ℤ) : ∑ k ∈ s, W (x + k * period) ≤ 1

def mixWindow (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j, D.weight j * W (x + D.shift j)

theorem logWindow_mix {l : ℝ} {W : ℝ → ℝ} (h : LogWindow l W) :
    LogWindow l (mixWindow D W) := by
  constructor
  · intro x
    exact sum_nonneg (fun j _ => mul_nonneg (D.nonneg j) (h.nonneg _))
  · intro x y
    have hu := sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (h.lip (x + D.shift j) (y + D.shift j)) (D.nonneg j))
    simp only [add_sub_add_right_eq_sub,mul_add,sum_add_distrib,← sum_mul,D.total,one_mul] at hu
    exact hu
  · intro x s
    unfold mixWindow
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun j _ => ?_)) D.total.le
    rw [← mul_sum]
    apply mul_le_of_le_one_right (D.nonneg j)
    simpa only [add_right_comm x (D.shift j)] using h.periodize (x+D.shift j) s

def sampleTerm (W : ℝ → ℝ) (T u R : ℝ) (p : Nat.Primes) : ℝ :=
  primeLogWeight p * (if |Real.log p.val - T + u| ≤ R then
    W (Real.log p.val - T + u) else 0)

def primeSample (W : ℝ → ℝ) (T u R : ℝ) : ℝ :=
  ∑' p, sampleTerm W T u R p

theorem sampleTerm_summable (W : ℝ → ℝ) (T u R : ℝ) :
    Summable (sampleTerm W T u R) := by
  apply summable_of_hasFiniteSupport
  refine ((Set.finite_Iic ⌊Real.exp (R+T-u)⌋₊).preimage
    Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p hp
  have he : |Real.log p.val - T + u| ≤ R := by
    by_contra hn
    exact hp (by simp [sampleTerm,hn])
  apply Nat.le_floor
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast p.prop.pos)]
  linarith [le_abs_self (Real.log p.val - T + u)]

theorem primeSample_mix (W : ℝ → ℝ) (T u R : ℝ) :
    primeSample (mixWindow D W) T u R =
      ∑ j, D.weight j * primeSample (fun x => W (x + D.shift j)) T u R := by
  let f (j : ι) := sampleTerm (fun x => W (x + D.shift j)) T u R
  have hh (j : ι) (_ : j ∈ Finset.univ) :
      Summable (fun p => D.weight j * f j p) :=
    (sampleTerm_summable _ _ _ _).mul_left _
  unfold primeSample
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hh]
  apply tsum_congr
  intro p
  simp only [sampleTerm,mixWindow,f]
  split
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp

/-- A common cutoff contains every shifted cutoff as soon as the
extra radius covers the shift. -/
theorem primeSample_shift {W : ℝ → ℝ} (h : ∀ x, 0 ≤ W x)
    {T u R L d : ℝ} (hd : |d| + R ≤ L) :
    primeSample W T (u+d) R ≤ primeSample (fun x => W (x+d)) T u L := by
  apply Summable.tsum_le_tsum _ (sampleTerm_summable ..) (sampleTerm_summable ..)
  intro p
  unfold sampleTerm
  apply mul_le_mul_of_nonneg_left _ (primeLogWeight_pos p).le
  by_cases hu : |Real.log p.val - T + (u+d)| ≤ R
  · have hc : |Real.log p.val - T + u| ≤ L := by
      exact abs_le.mpr ⟨by linarith [abs_le.mp hu,neg_le_abs d,le_abs_self d],
        by linarith [abs_le.mp hu,neg_le_abs d,le_abs_self d]⟩
    rw [ite_eq_left hu,ite_eq_left hc,← add_assoc]
  · rw [ite_eq_right hu]
    split
    · exact h _
    · exact le_rfl

theorem primeSample_average {W : ℝ → ℝ} (h : ∀ x, 0 ≤ W x)
    {T u R L : ℝ} (hd : ∀ j, |D.shift j| + R ≤ L) :
    ∑ j, D.weight j * primeSample W T (u+D.shift j) R ≤ primeSample (mixWindow D W) T u L := by
  rw [primeSample_mix]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (primeSample_shift h (hd j)) (D.nonneg j))

end
end MathPapers.LindelofHypothesis
