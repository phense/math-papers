module

public import VonKochPrimeError.SingleFinite
public import VonKochPrimeError.Core

/-!
# A single fixed finite prime sum characterizes the von Koch bound

This module uses no prime discrepancy comparison. The implication from
the prime count back to the sign uses the reverse Abel identity in the
conditional core.
-/

@[expose] public section
open Real Filter

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- The uniform von Koch bound includes all real x ≥ 2. -/
def VonKoch : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x| ≤ C * √x * log x

theorem rh_iff_von_koch : RiemannHypothesis ↔ VonKoch := by
  refine ⟨fun h => h.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log,?_⟩
  rintro ⟨C,hC,h⟩
  refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr
    fun ε hε => ⟨C/ε,by positivity,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith
  refine (h x hx).trans ?_
  rw [rpow_add hx₀,← sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left (log_le_rpow_div hx₀.le hε)
    (mul_nonneg hC.le (sqrt_nonneg _))).trans_eq (by ring)

theorem sign_iff_von_koch {P : ℝ} (hp : 0 < P) :
    (∀ᶠ t : ℝ in atTop, sample P t ≤ P) ↔ VonKoch :=
  (sign_iff_rh hp).trans rh_iff_von_koch

theorem primeSum_iff_von_koch {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    (∀ᶠ n : ℕ in atTop, primeSum q ((n:ℝ)^a) ≤ log q) ↔ VonKoch :=
  (primeSum_iff_rh hq ha).trans rh_iff_von_koch

theorem product_iff_von_koch {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    (∀ n : ℕ, 0 < n → primeProduct q (n^k) < comparison q (n^k)) ↔ VonKoch :=
  (product_iff_rh hq hk).trans rh_iff_von_koch

end
end MathPapers.VonKochPrimeError.Single
