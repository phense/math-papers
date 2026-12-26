module

public import VonKochPrimeError.SquarePrecision
public import VonKochPrimeError.Readout

/-!
# Recovering the three prime errors from noisy square samples

The geometric factor is uniform in the depth. The bound also tracks
the effect of changing q and of increasing the allowed data error.
-/

@[expose] public section
open Real Set Filter Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def squareEstimate (q : ℝ) (F : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -x * ∑ j ∈ Finset.range n, squareRead F (q^(j+1)*x)

/-- A finite stability estimate for the inverse of the dilation
difference. Only values on the orbit of x are needed. -/
theorem sum_error {x q A : ℝ} (hq : 1 < q) (hx : 0 < x) (hA : 0 ≤ A)
    (f g : ℝ → ℝ) (n : ℕ)
    (h : ∀ j < n, |g (q^(j+1)*x) - difference q f (q^(j+1)*x)| ≤ A / √(q^(j+1)*x)) :
    |(∑ j ∈ Finset.range n, g (q^(j+1)*x)) - (f (q^n*x) - f x)| ≤
      A/(√q-1) / √x := by
  have hp : 0 < q := by linarith
  have hs : 1 < √q := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
  have hd := sub_pos.mpr hs
  let L (j : ℕ) := A/(√q-1) / √(q^j*x)
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      |g (q^(j+1)*x) - (f (q^(j+1)*x) - f (q^j*x))| ≤ L j - L (j+1) := by
    have hh := h j (Finset.mem_range.mp hj)
    rw [difference,pow_succ',mul_assoc,mul_div_cancel_left₀ _ hp.ne'] at hh
    unfold L
    rw [pow_succ',mul_assoc]
    refine hh.trans_eq ?_
    have h₀ : 0 < √(q^j*x) := by positivity
    rw [Real.sqrt_mul hp.le]
    field_simp
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun j => f (q^j*x)),pow_zero,one_mul,
    Finset.sum_range_sub' L] at ht
  exact ht.trans ((sub_le_self _ (by unfold L; positivity : 0 ≤ L n)).trans_eq (by simp [L]))

theorem square_telescope :
    ∃ B : ℝ, 0 < B ∧ ∀ {q M : ℝ} {F : ℕ → ℝ}, 1 < q → 0 ≤ M → Accurate q M F →
      ∀ (n : ℕ) {x : ℝ}, 9 ≤ x →
      |squareEstimate q F n x - (x*bias x - x*bias (q^n*x))| ≤
        (B*(1+√q)+256*M)/(√q-1) * √x := by
  obtain ⟨B,hB,h⟩ := accurate_bound
  refine ⟨B,hB,fun {q M F} hq hM hF n {x} hx => ?_⟩
  have hp : 0 < q := by linarith
  have hx₀ : 0 < x := by linarith
  have ht := sum_error hq hx₀ (by positivity : 0 ≤ B*(1+√q)+256*M) bias (squareRead F) n
    (fun j _ => h hq hM hF (hx.trans (le_mul_of_one_le_left hx₀.le (one_le_pow₀ hq.le)))
      (by
        rw [pow_succ',mul_assoc]
        exact le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq.le) (by linarith))))
  rw [squareEstimate,show x*bias x - x*bias (q^n*x) = -x*(bias (q^n*x) - bias x) by ring,
    ← mul_sub,abs_mul,abs_neg,abs_of_pos hx₀]
  refine (mul_le_mul_of_nonneg_left ht hx₀.le).trans_eq ?_
  have h₀ := sqrt_pos_of_pos hx₀
  rw [mul_comm x,div_mul_eq_mul_div,div_eq_iff h₀.ne',mul_assoc,Real.mul_self_sqrt hx₀.le]

/-- Recover all three errors from any admissible sequence. The
geometric stability cost remains bounded as n increases. -/
theorem square_reconstruct (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ {q M : ℝ} {F : ℕ → ℝ} {n : ℕ} {x c : ℝ},
      1 < q → 0 ≤ M → Accurate q M F → exp 120 ≤ x → |c| ≤ 2 → log x^4 ≤ q^n →
      let K := 3+(B*(1+√q)+256*M)/(√q-1)
      |psi x - x - squareEstimate q F n x| ≤ K * √x ∧
      |theta x - x - squareEstimate q F n x| ≤ K * √x ∧
      |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x -
        squareEstimate q F n x| ≤ K * √x := by
  obtain ⟨B,hB,h⟩ := square_telescope
  refine ⟨B,hB,fun {q M F n x c} hq hM hF hx hc hn => ?_⟩
  have he := large_x hx
  have ht := abs_le.mp (h hq hM hF n (show 9 ≤ x by linarith))
  have hu := abs_le.mp (far_error rh hx hn)
  have hs := sqrt_nonneg x
  have hh {Z : ℝ} (hz : |Z - x*bias x| ≤ 11/4 * √x) :
      |Z - squareEstimate q F n x| ≤ (3+(B*(1+√q)+256*M)/(√q-1)) * √x := by
    rw [abs_le]
    have := abs_le.mp hz
    constructor <;> linarith
  exact ⟨hh ((bias_psi rh he).trans (by linarith)),
    hh ((bias_theta rh he).trans (by linarith)),hh (bias_count rh hx hc)⟩

/-- Allowing the dilation to depend on x reduces the reconstruction
to a single triple. The input errors need only be controlled at the
three indices in question. -/
theorem one_triple (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ {q E : ℝ} {F : ℕ → ℝ} {x c : ℝ},
      exp 120 ≤ x → |c| ≤ 2 → log x^4 ≤ q →
      (∀ i : ℕ, firstIndex (q*x) ≤ i → i ≤ firstIndex (q*x)+2 →
        |F i - squareValues q i| ≤ E) →
      let T := -x * squareRead F (q*x)
      let R := B * √x + 256*E*q*x^2
      |psi x - x - T| ≤ R ∧ |theta x - x - T| ≤ R ∧
      |((⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c)*log x - T| ≤ R := by
  obtain ⟨B,hB,h⟩ := square_bound
  refine ⟨3+2*B,by positivity,fun {q E F x c} hx hc hq hF => ?_⟩
  have he := large_x hx
  have hx₀ : 0 < x := by linarith
  have hl := (le_log_iff_exp_le hx₀).mpr hx
  have hq' : 1 < q := (one_lt_pow₀ (by linarith : 1 < log x) (by decide : (4:ℕ) ≠ 0)).trans_le hq
  have hp : 0 < q := by linarith
  have hs : 1 < √q := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq'
  have hu : 9 ≤ q*x := le_trans (by linarith : 9 ≤ x) (le_mul_of_one_le_left hx₀.le hq'.le)
  have ht := h q (q*x) hq' (le_mul_of_one_le_right hp.le (by linarith))
  have hd : |squareRead F (q*x) - squareRead (squareValues q) (q*x)| ≤ 256*E*(q*x) := by
    rw [squareRead_sub]
    exact squareRead_upper hu hF
  have hc' : |squareRead F (q*x) - (bias (q*x)-bias x)| ≤ 256*E*(q*x) + 2*B/√x := by
    rw [difference,mul_div_cancel_left₀ _ hp.ne',Real.sqrt_mul hp.le] at ht
    refine (abs_sub_le _ (squareRead (squareValues q) (q*x)) _).trans (add_le_add hd ?_)
    refine ht.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1+√q ≤ 2*√q by linarith)
      (by positivity : 0 ≤ B * √x)]
  have hw := mul_le_mul_of_nonneg_left hc' hx₀.le
  rw [← abs_of_pos hx₀,← abs_mul,abs_of_pos hx₀,
    show x * (256*E*(q*x)+2*B/√x) = 256*E*q*x^2+2*B*√x by
      rw [mul_add,← mul_div_assoc,show x * (2*B) / √x = 2*B*√x by
        have := sqrt_pos_of_pos hx₀
        field_simp
        rw [sq_sqrt hx₀.le]]
      ring,abs_le] at hw
  have hr := abs_le.mp (far_error rh hx hq)
  have hh {Z : ℝ} (hz : |Z - x*bias x| ≤ 11/4 * √x) :
      |Z - -x * squareRead F (q*x)| ≤ (3+2*B)*√x + 256*E*q*x^2 := by
    rw [abs_le]
    have := abs_le.mp hz
    constructor <;> linarith [sqrt_nonneg x]
  exact ⟨hh ((bias_psi rh he).trans (by linarith [sqrt_nonneg x])),
    hh ((bias_theta rh he).trans (by linarith [sqrt_nonneg x])),hh (bias_count rh hx hc)⟩

end
end MathPapers.VonKochPrimeError.Single
