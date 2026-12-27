-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Reconstruction

/-!
# Certifying the full optimum from finitely many endpoint measurements

The support lines give upper and lower sums with a telescoping difference.
The hypotheses on the data concern just the specified positive grid points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace MathPapers.FiniteBandFourierOptimization.Cutoff

open Plane

variable {a T δ h : ℝ} {n : ℕ} {r : ℕ → ℝ}

/-- The sum uses measurements with indices 1 through n. -/
def observations (r : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (r (k+1)-1)/((k+1 : ℕ):ℝ)

/-- Only finitely many optimization problems are assumed solved. -/
def GridData (r : ℕ → ℝ) (n : ℕ) (a h : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ μ : Measure ℝ,
    Solves μ a (k*h) ∧ r k = ‖charFun μ (k*h)‖

theorem initial_bracket (ht : 0 < T) :
    -T ≤ relativeValue T ∧ relativeValue T ≤ terminal T - 1 := by
  constructor
  · obtain ⟨hi,he⟩ := terminal_head ht
    have hc : IntegrableOn (fun _ ↦ (-1:ℝ)) (Ioc 0 T) :=
      integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    have hh := setIntegral_mono_on hc hi measurableSet_Ioc fun t hx ↦
      (le_div_iff₀ hx.1).mpr (by linarith only [(terminal_range hx.1).2.2])
    rw [he,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht.le,smul_eq_mul] at hh
    linarith only [hh]
  obtain ⟨L,hl⟩ := (selected_solves T).priced ht
  have hh := hl.global (point_law (a:=0) le_rfl)
  rw [hl.balance] at hh
  unfold relativeValue terminal
  linarith only [hh]

/-- A right sum on dimensionless nodes. The reading at index zero is never used. -/
def rightSum (x r : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (x (k+1)-x k)*((r (k+1)-1)/x (k+1))

/-- If each width is q times the preceding width, the same observations
give the left sum by a shift of the indices. -/
theorem progression_bracket {x : ℕ → ℝ} {q : ℝ} (hz : x 0 = 0)
    (hp : ∀ k : ℕ, 0 < k → 0 < x k)
    (hw : ∀ k : ℕ, x (k+2)-x (k+1) = q*(x (k+1)-x k)) (hn : 0 < n) :
    let S := rightSum x (fun k ↦ terminal (x k)) n
    q*S - x 1 - (x (n+1)-x n)*((terminal (x n)-1)/x n) ≤ relativeValue (x n) ∧
    relativeValue (x n) ≤ S := by
  dsimp only
  induction n, hn using Nat.le_induction with
  | base =>
    have h := hp 1 one_pos
    have he := hw 0
    rw [hz,sub_zero] at he
    rw [rightSum, Finset.sum_range_one, hz, sub_zero, Nat.zero_add, he,
      mul_div_cancel₀ _ h.ne',mul_assoc,mul_div_cancel₀ _ h.ne']
    simpa [sub_right_comm] using initial_bracket h
  | succ k hk ih =>
    have hl := affine_bound (hp k hk) (hp (k+1) (Nat.succ_pos k))
    have hu := affine_bound (hp (k+1) (Nat.succ_pos k)) (hp k hk)
    unfold rightSum at *
    rw [Finset.sum_range_succ, hw]
    constructor <;> linarith only [ih.1, ih.2, hl, hu]

theorem uniform_sum (hd : 0 < δ) (r : ℕ → ℝ) (n : ℕ) :
    rightSum (fun k ↦ k*δ) r n = observations r n := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [show ((k+1:ℕ):ℝ)*δ-(k:ℝ)*δ = δ by push_cast; ring]
  rw [mul_comm ((k+1:ℕ):ℝ) δ, div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀ _ hd.ne']

theorem mesh_bracket (hd : 0 < δ) (hn : 0 < n) :
    let u : ℕ → ℝ := fun k ↦ terminal (k*δ)
    observations u n - δ - (u n-1)/n ≤ relativeValue (n*δ) ∧
    relativeValue (n*δ) ≤ observations u n := by
  have hh := progression_bracket (x:=fun k ↦ k*δ) (q:=1) (by simp)
    (fun k h ↦ by positivity) (fun k ↦ by push_cast; ring) hn
  dsimp only at hh ⊢
  rw [uniform_sum hd,one_mul,Nat.cast_one,one_mul,
    show ((n+1:ℕ):ℝ)*δ-(n:ℝ)*δ = δ by push_cast;ring] at hh
  have he (m : ℝ) (z : ℝ) : δ * (z/(m*δ)) = z/m := by
    rw [mul_comm m,div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ hd.ne']
  rwa [he] at hh

theorem GridData.matches (data : GridData r n a h) (ha : 0 < a) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ n) : r k = terminal (k*(a*h)) := by
  obtain ⟨μ,hm,he⟩ := data k hk hu
  have hp : 0 < k := hk
  rw [he, mul_left_comm (k:ℝ) a h, hm.terminal_scaled ha (by positivity)]

theorem GridData.bracket (data : GridData r n a h) (ha : 0 < a) (hh : 0 < h) (hn : 0 < n) :
    let B := log (n*h) + observations r n
    B - a*h + (1-r n)/n + (-log (1-r n)-r n) ≤ fullValue-log a ∧
    fullValue-log a ≤ B + log (1+2*π/(n*(a*h))) := by
  have hp : 0 < (n:ℝ)*(a*h) := by positivity
  have he : observations r n = observations (fun k ↦ terminal (k*(a*h))) n := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [data.matches ha hh (Nat.succ_pos k) (Finset.mem_range.mp hk)]
  obtain ⟨hl,hu⟩ := mesh_bracket (mul_pos ha hh) hn
  have hr := (terminal_remainder hp).2
  rw [(terminal_tail hp).2] at hr
  have hv := (log_error hp).1
  have ht : log (n*(a*h)) = log a + log (n*h) := by
    rw [mul_left_comm (n:ℝ) a h,log_mul ha.ne' (by positivity)]
  dsimp only
  have hsign (x : ℝ) : (1-x)/(n:ℝ) = -((x-1)/n) := by ring
  rw [he,data.matches ha hh hn le_rfl,hsign]
  constructor <;> linarith only [hl,hu,hr,hv,ht]

theorem GridData.error (data : GridData r n a h) (ha : 0 < a) (hh : 0 < h) (hn : 0 < n) :
    |log (n*h) + observations r n - (fullValue-log a)| ≤ max (a*h) (2*π/(n*(a*h))) := by
  obtain ⟨hl,hu⟩ := data.bracket ha hh hn
  have hp : 0 < (n:ℝ)*(a*h) := by positivity
  have he := data.matches ha hh hn le_rfl
  have ht : 0 ≤ (1-r n)/(n:ℝ) := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (terminal_range hp).2.1) (by positivity)
  have hb : 0 ≤ -log (1-r n)-r n := by
    rw [he]
    exact (by positivity : 0 ≤ (terminal (n*(a*h)))^2/2).trans (terminal_remainder hp).1
  apply abs_le.mpr
  constructor
  · linarith only [hu,(log_error hp).2,le_max_right (a*h) (2*π/(n*(a*h)))]
  linarith only [hl,ht,hb,le_max_left (a*h) (2*π/(n*(a*h)))]

theorem GridData.balanced {a : ℝ} (ha : 0 < a) (hn : 0 < n)
    (data : GridData r n a (√(2*π/n)/a)) :
    |log (n*(√(2*π/n)/a)) + observations r n - (fullValue-log a)| ≤ √(2*π/n) := by
  have hs : 0 < √(2*π/n) := by positivity
  have he : 2*π/((n:ℝ)*√(2*π/n)) = √(2*π/n) := by
    rw [div_eq_iff (by positivity), mul_left_comm, ← sq, sq_sqrt (by positivity)]
    field_simp
  have hh := data.error ha (div_pos hs ha) hn
  rwa [mul_div_cancel₀ _ ha.ne',he,max_self] at hh

end MathPapers.FiniteBandFourierOptimization.Cutoff
