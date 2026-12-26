module

public import VonKochPrimeError.LocalMean

/-!
# Uniform local control of the high zeros

Use the Jensen bound only within each occupied unit interval.
The estimates apply to arbitrary subsets of a dyadic shell.
A weighted square inequality then sums all shells above the cutoff.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory RiemannZeta
open scoped Topology Classical ComplexConjugate

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

private theorem unit_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : ℝ} (S : Finset ℂ), S ⊆ zetaZerosInBox 0 U →
      (∀ s ∈ S, ∀ z ∈ S, |s.im-z.im| ≤ 1) → 0 ≤ U →
      ∑ z ∈ S, (zetaZeroOrder z : ℝ) ≤ C * log (U+2) := by
  obtain ⟨C,hC,h⟩ := exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨C,hC,fun {U} S hS hd hu => ?_⟩
  rcases S.eq_empty_or_nonempty with he|⟨s,hs⟩
  · rw [he,sum_empty]
    exact mul_nonneg hC.le (log_nonneg (by linarith))
  have sub : S ⊆ zetaZerosInClosedBall ((2:ℂ)+s.im*Complex.I) 4 := by
    intro z hz
    obtain ⟨hl,hr⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl (hS hz)
    have hne : z ≠ 1 := fun h1 => by simp [h1] at hr
    refine mem_zetaZerosInClosedBall.mpr ⟨?_,(riemannZeta₁_eq_zero_iff hne).mpr
      (mem_zetaZerosInBox.mp (hS hz)).1⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.add_re,Complex.re_ofNat,Complex.mul_re,Complex.ofReal_re,
      Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_zero,sub_zero,add_zero,
      Complex.sub_im,Complex.add_im,Complex.im_ofNat,Complex.mul_im,mul_one,zero_add]
    rw [abs_of_nonpos (by linarith : z.re-2 ≤ 0)]
    linarith [hd z hz s hs]
  have hc := h s.im
  rw [Nat.cast_sum] at hc
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans
    (hc.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) hC.le))
  exact add_le_add_left (mem_zetaZerosInBox.mp (hS hs)).2.2.2 _

private lemma kernel_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (1 + (i:ℝ)^2) ≤ 4 := by
  have hh : ∑ i ∈ Finset.range n, 1 / (1+(i:ℝ)^2) ≤ 4 - 4/(n+1:ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have h : 1 / (1+(n:ℝ)^2) ≤ 4/(n+1:ℝ) - 4/(n+1+1:ℝ) := by
        field_simp
        nlinarith [sq_nonneg ((n:ℝ) - 1/2)]
      linarith
  exact hh.trans (sub_le_self _ (by positivity))

private def kernel (t : ℝ) (z : ℂ) : ℝ :=
  (zetaZeroOrder z : ℝ) / (1+(t-z.im)^2)

private lemma one_side {U C t : ℝ} (hu : 0 ≤ U) (S : Finset ℂ) (hS : S ⊆ zetaZerosInBox 0 U)
    (hc : 0 < C) (hm : ∀ s : Finset ℂ, s ⊆ zetaZerosInBox 0 U →
      (∀ z ∈ s, ∀ y ∈ s, |z.im-y.im| ≤ 1) → 0 ≤ U →
        ∑ z ∈ s, (zetaZeroOrder z : ℝ) ≤ C * log (U+2))
    (d : ℂ → ℝ) (hd : ∀ z ∈ S, 0 ≤ d z ∧ d z = |t-z.im|)
    (hpair : ∀ z ∈ S, ∀ y ∈ S, |z.im-y.im| = |d z-d y|) :
    ∑ z ∈ S, kernel t z ≤ C * log (U+2) * 4 := by
  let f (z : ℂ) := ⌊d z⌋₊
  let sectionAt (n : ℕ) := S.filter fun z => f z = n
  let m := S.sup f + 1
  have hidx (z : ℂ) (hz : z ∈ S) : f z ∈ Finset.range m :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := f) hz))
  have hcell (n : ℕ) (z : ℂ) (hz : z ∈ sectionAt n) :
      z ∈ S ∧ (n:ℝ) ≤ d z ∧ d z < (n:ℝ)+1 := by
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    rw [← h']
    exact ⟨h,Nat.floor_le (hd z h).1,Nat.lt_floor_add_one _⟩
  have hpart (n : ℕ) : ∑ z ∈ sectionAt n, kernel t z ≤
      C * log (U+2) * (1/(1+(n:ℝ)^2)) := by
    have hsub : sectionAt n ⊆ zetaZerosInBox 0 U :=
      fun z hz => hS (hcell n z hz).1
    have hs : ∀ z ∈ sectionAt n, ∀ y ∈ sectionAt n, |z.im-y.im| ≤ 1 := by
      intro z hz y hy
      obtain ⟨hz',hz₀,hz₁⟩ := hcell n z hz
      obtain ⟨hy',hy₀,hy₁⟩ := hcell n y hy
      rw [hpair z hz' y hy']
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm _ hsub hs hu) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hz',hz₀,_⟩ := hcell n z hz
    unfold kernel
    rw [← sq_abs (t-z.im),← (hd z hz').2,← div_eq_mul_one_div]
    gcongr
  calc
    _ = ∑ n ∈ Finset.range m, ∑ z ∈ sectionAt n, kernel t z := by
      simp only [sectionAt,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun z hz => by simp [hidx z hz]
    _ ≤ ∑ n ∈ Finset.range m, C * log (U+2) * (1/(1+(n:ℝ)^2)) :=
      sum_le_sum fun n _ => hpart n
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (kernel_sum _) (mul_nonneg hc.le (log_nonneg (by linarith)))

theorem kernel_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : ℝ}, 0 ≤ U → ∀ S ⊆ zetaZerosInBox 0 U, ∀ t : ℝ,
      ∑ z ∈ S, (zetaZeroOrder z : ℝ) / (1+(t-z.im)^2) ≤ C * log (U+2) := by
  obtain ⟨C,hC,hm⟩ := unit_mass
  refine ⟨8*C,by positivity,fun {U} hu S hS t => ?_⟩
  have hl := one_side (t := t) hu (S.filter fun z => z.im ≤ t)
    ((filter_subset _ _).trans hS) hC hm (fun z => t-z.im)
    (fun z hz => ⟨sub_nonneg.mpr (mem_filter.mp hz).2,
      (abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hz).2)).symm⟩)
    (fun z _ y _ => by rw [sub_sub_sub_cancel_left,abs_sub_comm])
  have hr := one_side (t := t) hu (S.filter fun z => ¬ z.im ≤ t)
    ((filter_subset _ _).trans hS) hC hm (fun z => z.im-t)
    (fun z hz => by
      have hle := (not_le.mp (mem_filter.mp hz).2).le
      exact ⟨sub_nonneg.mpr hle,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]⟩)
    (fun z _ y _ => by rw [sub_sub_sub_cancel_right])
  have he := add_le_add hl hr
  rw [sum_filter_add_sum_filter_not] at he
  unfold kernel at he
  linarith


def energy (S : Finset ℂ) (A : ℝ) : ℝ := ∫ t in A..A+1, ‖wave S t‖^2

/-- Only zeros in one shell are needed, so the kernel estimate may use
the common upper height instead of a different bound at each zero. -/
theorem weighted_dyadic_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ S ⊆ shell T (2*T), ∀ A : ℝ,
      ∀ (a : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ ρ ∈ S, ‖a ρ‖ ≤ M) →
      (∫ t in A..A+1, ‖∑ ρ ∈ S, (zetaZeroOrder ρ : ℂ) * a ρ * phase ρ.im t‖^2)
        ≤ B * T * (log T)^2 * M^2 := by
  obtain ⟨C,hC,h⟩ := kernel_bound
  obtain ⟨D,hD,hcnt⟩ := exists_zetaZeroCount_zero_le
  refine ⟨72*C*D,by positivity,fun T ht S hS A a M hM ha => ?_⟩
  have ht₀ : 0 < T := by linarith
  have hl : 0 < log T := log_pos (by linarith)
  have hl' : log (2*T) ≤ 2*log T := by
    rw [log_mul (by norm_num) ht₀.ne']
    linarith [log_le_log (by norm_num) ht]
  have hl'' : log (2*T+2) ≤ 3*log T := by
    have hu : 2*T+2 ≤ 2*(2*T) := by linarith
    have hd := log_le_log (by positivity) hu
    rw [log_mul (by norm_num : (0:ℝ) < 2).ne' (by positivity : 2*T ≠ 0)] at hd
    linarith [log_le_log (by norm_num) ht]
  have hbox : S ⊆ zetaZerosInBox 0 (2*T) := fun _ hz => (mem_shell.mp (hS hz)).1
  have hc : ∑ z ∈ S, (zetaZeroOrder z : ℝ) ≤ D*(2*T)*(2*log T) := by
    have he := hcnt (2*T) (by linarith)
    rw [zetaZeroCount,Nat.cast_sum] at he
    exact (sum_le_sum_of_subset_of_nonneg hbox (fun _ _ _ => Nat.cast_nonneg _)).trans
      (he.trans (mul_le_mul_of_nonneg_left hl' (by positivity)))
  have hb := local_mean S (fun z => zetaZeroOrder z) (fun _ _ => Nat.cast_nonneg _)
    a Complex.im A
  simp only [Complex.ofReal_natCast] at hb
  refine hb.trans ?_
  calc
    _ ≤ 6 * ∑ z ∈ S, (zetaZeroOrder z : ℝ) * M^2 * (C * (3*log T)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun z hz => ?_
      have hm := (h (by positivity) S hbox z.im).trans
        (mul_le_mul_of_nonneg_left hl'' hC.le)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ha z hz) 2) (by positivity)) hm
          (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 6 * (D*(2*T)*(2*log T) * M^2 * (C*(3*log T))) := by
      rw [← sum_mul,← sum_mul]
      gcongr
    _ = _ := by ring

theorem dyadic_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ S ⊆ shell T (2*T), ∀ A : ℝ,
      energy S A ≤ B * (log T)^2 / T := by
  obtain ⟨B,hB,h⟩ := weighted_dyadic_energy
  refine ⟨B,hB,fun T ht S hS A => ?_⟩
  have ht₀ : 0 < T := by linarith
  have he := h T ht S hS A (fun z => z⁻¹) T⁻¹ (by positivity) (by
    intro z hz
    rw [norm_inv]
    exact inv_anti₀ ht₀ ((mem_shell.mp (hS hz)).2.le.trans (Complex.abs_im_le_norm _)))
  simp only [← div_eq_mul_inv] at he
  exact he.trans_eq (by field_simp)

private lemma split_energy {T V U : ℝ} (ht : T ≤ V) (hu : V ≤ U) (A : ℝ) :
    energy (shell T U) A ≤ 5 * energy (shell T V) A + 5/4 * energy (shell V U) A := by
  have he (t : ℝ) : wave (shell T U) t = wave (shell T V) t + wave (shell V U) t := by
    linear_combination (norm := ring) partialSum_split ht t + partialSum_split hu t -
      partialSum_split (ht.trans hu) t
  have hc (S : Finset ℂ) : Continuous (fun t => ‖wave S t‖^2) := (wave_continuous S).norm.pow _
  unfold energy
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc _).intervalIntegrable .. |>.const_mul _)
      ((hc _).intervalIntegrable .. |>.const_mul _)]
  refine intervalIntegral.integral_mono_on (by linarith) ((hc _).intervalIntegrable ..)
    ((((hc _).intervalIntegrable ..).const_mul _).add (((hc _).intervalIntegrable ..).const_mul _))
    (fun t _ => ?_)
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (2*‖wave (shell T V) t‖ - ‖wave (shell V U) t‖/2)]

lemma shell_subset {T U V : ℝ} (hu : U ≤ V) : shell T U ⊆ shell T V := by
  intro z hz
  obtain ⟨hb,hl⟩ := mem_shell.mp hz
  exact mem_shell.mpr ⟨box_mono hu hb,hl⟩


/-- The constant is independent of the observation interval and the
upper cutoff, with no hypothesis on the real parts of the zeros. -/
theorem tail_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 32 ≤ T → ∀ U A : ℝ,
      energy (shell T U) A ≤ B * (log T)^2 / T := by
  obtain ⟨B,hB,h⟩ := dyadic_energy
  refine ⟨50*B,by positivity,fun T ht U A => ?_⟩
  have ht₀ : 0 < T := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/T) (by norm_num : (1:ℝ) < 2)
  have he : U ≤ (2:ℝ)^n*T := ((div_lt_iff₀ ht₀).mp hn).le
  clear hn ht₀
  have hbase (V : ℝ) (hv : 32 ≤ V) (hu : U ≤ 2*V) :
      energy (shell V U) A ≤ 50*B*log V^2/V := by
    refine (h V (by linarith) _ (shell_subset hu) A).trans ?_
    have hp : 0 < V := by linarith
    gcongr
    linarith
  induction n generalizing T with
  | zero =>
    rw [pow_zero] at he
    exact hbase _ ht (by linarith)
  | succ n ih =>
    rcases le_or_gt U (2*T) with hu|hu
    · exact hbase _ ht hu
    have ht₀ : 0 < T := by linarith
    have hl : 0 < log T := log_pos (by linarith)
    have hlog : log (2*T) ≤ 6/5 * log T := by
      have hh := log_le_log (by norm_num : (0:ℝ) < 2^5) (show (2:ℝ)^5 ≤ T by norm_num; exact ht)
      rw [log_pow] at hh
      push_cast at hh
      rw [log_mul (by norm_num) ht₀.ne']
      linarith
    rw [pow_succ,mul_assoc] at he
    refine (split_energy (by linarith : T ≤ 2*T) hu.le A).trans ?_
    have h₁ := h T (by linarith) _ (Subset.refl (shell T (2*T))) A
    have h₂ := ih (2*T) (by linarith) he
    calc
      _ ≤ 5*(B*log T^2/T) + 5/4*(50*B*(6/5*log T)^2/(2*T)) := by
        have hpos : 0 < log (2*T) := log_pos (by linarith)
        refine add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left (h₂.trans ?_) (by norm_num))
        gcongr
      _ = _ := by field_simp; ring

end
end MathPapers.VonKochPrimeError.Spectrum
