module

public import MersennePrimes.RootEndpoint
import Mathlib.Tactic

/-! Translate the quadratic logarithmic deficit into a two-term bound for the actual root count. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem root_budget_algebra {x w b C T y : ℝ} (hx : 0 < x) (hl : 0 < log x)
    (hy : 0 < y+2*log x) (ht : T < 2*C+b*y+C*y/log x)
    (hw : w*(y+2*log x) ≤ 2*b*x + T*(x/log x)) :
    w*log x < b*x+C*(x/log x) := by
  apply lt_of_mul_lt_mul_right _ hy.le
  calc
    _ = w*(y+2*log x)*log x := by ring
    _ ≤ (2*b*x+T*(x/log x))*log x := mul_le_mul_of_nonneg_right hw hl.le
    _ = 2*b*x*log x+T*x := by rw [add_mul,mul_assoc T,div_mul_cancel₀ _ hl.ne']
    _ < 2*b*x*log x+(2*C+b*y+C*y/log x)*x :=
      add_lt_add_right (mul_lt_mul_of_pos_right ht hx) _
    _ = _ := by field_simp; ring

theorem root_budget_general {c C : ℝ} (hc : 0 < c)
    (hC : (c-(log 2/2)*log c)/2 < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      log (rootCount p) < (log 2/2)*p+C*(p/log p) := by
  let b := log 2/2
  obtain ⟨T,ht,ht'⟩ := exists_between (show c < 2*C+b*log c by unfold b; linarith)
  have he : Tendsto (fun x : ℝ ↦ C*log c/log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh := he.const_add (2*C+b*log c)
  rw [add_zero] at hh
  filter_upwards [root_deficit_quadratic hc ht,
    tendsto_natCast_atTop_atTop.eventually (hh.eventually (lt_mem_nhds ht')),
    tendsto_natCast_atTop_atTop.eventually ((quadratic_atTop hc).eventually
      (eventually_gt_atTop 1))] with p hw h hp' hp
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hy : 0 < log (c*(p:ℝ)^2) := log_pos hp'
  have hu := hw hp _ dvd_rfl
  rw [log_mul hc.ne' (by positivity),log_pow,Nat.cast_ofNat] at hy hu
  rw [rootCount_formula hp,Nat.cast_pow,log_pow]
  apply root_budget_algebra (b := b) (T := T) hp0 hl hy h
  unfold b
  linarith [(mersenne_total_log hp.pos).2]

end MersennePrimes
