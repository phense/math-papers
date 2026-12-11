module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.Farey.Sequence
public import PaperLib.NumberTheory.Farey.Discrepancy
public import MertensFareyLi.MertensBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.ArithmeticFunction.Mertens.ZetaZeros
import PaperLib.NumberTheory.Farey.MoebiusDilation
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import PaperLib.NumberTheory.MoebiusAsymptotics.LittlewoodRH

/-!
# Farey Sequences and the Franel–Landau–Mikolás Equivalences

This file formalizes the Farey sequence reformulations of the Riemann Hypothesis:
* Franel's (1924) exact `L^2` discrepancy identity relating `∑ δ_i^2` to weighted Möbius sums;
* Landau's (1924) `L^1` lower bound `|M(N)| ≤ 2π ∑ |δ_i|` (`N ≥ 2`);
* Mikolás's (1949) continuous `L^1` and `L^2` discrepancy identities and `|M(N)| ≤ 2π ∫₀¹ |D_N(x)| dx`;
* Explicit proof that no `L^∞` bound holds (`|D_N(1/(2N))| ≥ N/8`); and
* All four bidirectional equivalences between `RiemannHypothesis` and the `L^2`/`L^1` discrete
  and continuous Farey bounds.
-/

open Filter MeasureTheory
open scoped Asymptotics ArithmeticFunction ArithmeticFunction.Moebius ComplexConjugate Topology
open PaperLib.ArithmeticFunction

public section

namespace MathPapers.MertensFareyLi

/-! ### 1. Public Farey Discrepancy Sums and Continuous Norms -/

/-- The `i`-th Farey discrepancy shift `δ_i = r_i - i / A_N`, where `r_i = Rat.fareyElem N i`
and `A_N = Rat.fareyCard N`. -/
@[expose] noncomputable def fareyDelta (N i : ℕ) : ℝ :=
  (Rat.fareyElem N i : ℝ) - (i : ℝ) / (Rat.fareyCard N : ℝ)

/-- Discrete `L^1` Farey discrepancy `∑_{i=1}^{A_N} |r_i - i / A_N|`. -/
@[expose] noncomputable def fareyL1Sum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (Rat.fareyCard N), |fareyDelta N i|

/-- Discrete `L^2` Farey discrepancy `∑_{i=1}^{A_N} (r_i - i / A_N)^2`. -/
@[expose] noncomputable def fareyL2Sum (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (Rat.fareyCard N), (fareyDelta N i) ^ 2

/-- Continuous `L^1` Farey discrepancy `∫₀¹ |D_N(x)| dx`. -/
@[expose] noncomputable def fareyContL1 (N : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, |Rat.fareyDiscrepancy N x|

/-- Continuous `L^2` Farey discrepancy `∫₀¹ D_N(x)^2 dx`. -/
@[expose] noncomputable def fareyContL2 (N : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x) ^ 2

theorem fareyDelta_zero (N : ℕ) : fareyDelta N 0 = 0 := by
  simp [fareyDelta, Rat.fareyElem_zero]

theorem fareyDelta_fareyCard {N : ℕ} (hN : 1 ≤ N) :
    fareyDelta N (Rat.fareyCard N) = 0 := by
  have hA : (Rat.fareyCard N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.fareyCard_pos hN).ne'
  simp [fareyDelta, Rat.fareyElem_fareyCard hN, div_self hA]

/-- Exact equality `Rat.fareyCount N 1 = Rat.fareyCard N`. -/
theorem fareyCount_one_eq_fareyCard (N : ℕ) : Rat.fareyCount N 1 = Rat.fareyCard N := by
  rw [Rat.fareyCount_one, Rat.fareyCard_eq_sum_totient]

/-- Counting positive Farey fractions up to `r_i = Rat.fareyElem N i` yields `i`. -/
theorem fareyCount_fareyElem {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ Rat.fareyCard N) :
    Rat.fareyCount N (Rat.fareyElem N i : ℝ) = i := by
  rw [Rat.fareyCount_def]
  refine Eq.trans ?_ (by simp : (Finset.Icc 1 i).card = i)
  symm
  refine Finset.card_bij (fun j _ ↦ Rat.fareyElem N j) (fun j hj ↦ ?_)
    (fun a ha b hb hab ↦ ?_) (fun r hr ↦ ?_)
  · simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter]
    have hj_le : j ≤ Rat.fareyCard N := hj.2.trans hi
    refine ⟨Rat.fareyElem_mem_fareyFinset hN hj_le, ?_, ?_⟩
    · rw [← Rat.fareyElem_zero N]
      exact (Rat.strictMonoOn_fareyElem hN) (by simp) hj_le hj.1
    · exact Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hj_le hi hj.2)
  · simp only [Finset.mem_Icc] at ha hb
    exact (Rat.strictMonoOn_fareyElem hN).injOn (ha.2.trans hi) (hb.2.trans hi) hab
  · simp only [Finset.mem_filter] at hr
    rcases List.mem_iff_getElem.mp (Rat.mem_fareyList.mpr hr.1) with ⟨k, hk_lt, rfl⟩
    have hk_le : k ≤ Rat.fareyCard N := by
      have hlen : (Rat.fareyList N).length = Rat.fareyCard N + 1 :=
        Rat.length_fareyList_eq_add_one hN
      omega
    have hk_elem : (Rat.fareyList N)[k] = Rat.fareyElem N k := by
      have hsome := Rat.getElem?_fareyList_eq_some_fareyElem hk_lt
      rw [List.getElem?_eq_getElem hk_lt] at hsome
      exact Option.some.inj hsome
    rw [hk_elem] at hr
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Rat.fareyElem_zero] at hr
    have hki : k ≤ i := by
      by_contra hgt
      have hik : i < k := by omega
      have hlt : Rat.fareyElem N i < Rat.fareyElem N k :=
        (Rat.strictMonoOn_fareyElem hN) hi hk_le hik
      have hltR : (Rat.fareyElem N i : ℝ) < (Rat.fareyElem N k : ℝ) := Rat.cast_lt.mpr hlt
      linarith [hr.2.2]
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hki⟩, hk_elem.symm⟩

/-- Discrepancy at `Rat.fareyElem N i` equals `-A_N * fareyDelta N i`. -/
theorem fareyDiscrepancy_fareyElem {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ Rat.fareyCard N) :
    Rat.fareyDiscrepancy N (Rat.fareyElem N i : ℝ) = -(Rat.fareyCard N : ℝ) * fareyDelta N i := by
  have hA : (Rat.fareyCard N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.fareyCard_pos hN).ne'
  rw [Rat.fareyDiscrepancy_def, fareyCount_fareyElem hN hi, fareyCount_one_eq_fareyCard, fareyDelta]
  field_simp [hA]
  ring

/-- Explicit sharpness witness showing no `L^∞` Farey discrepancy bound holds:
for all `N ≥ 1`, `|D_N(1 / (2N))| ≥ N / 8`. -/
theorem abs_fareyDiscrepancy_inv_two_mul_ge {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) / 8 ≤ |Rat.fareyDiscrepancy N (1 / (2 * (N : ℝ)))| := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcount0 : Rat.fareyCount N (1 / (2 * (N : ℝ))) = 0 := by
    rw [Rat.fareyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr
    rintro ⟨hr_pos, hr_le⟩
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hnum1 : (1 : ℝ) ≤ (r.num : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hnum_pos
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    have hdenR : (r.den : ℝ) ≤ N := by exact_mod_cast (Rat.mem_fareyFinset.mp hr).2
    have hr_ge : (1 : ℝ) / N ≤ (r : ℝ) := by
      calc (1 : ℝ) / N ≤ 1 / (r.den : ℝ) := one_div_le_one_div_of_le hden_pos hdenR
        _ ≤ (r.num : ℝ) / (r.den : ℝ) := div_le_div_of_nonneg_right hnum1 hden_pos.le
        _ = (r : ℝ) := by rw [Rat.cast_def]
    have hlt : 1 / (2 * (N : ℝ)) < 1 / (N : ℝ) := by
      have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      linarith [show 1 / (2 * (N : ℝ)) = (1 / 2) * (1 / (N : ℝ)) by ring]
    linarith
  rw [Rat.fareyDiscrepancy_def, hcount0, fareyCount_one_eq_fareyCard, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)]
  have hcard := Rat.quarter_mul_sq_le_fareyCard N
  calc (N : ℝ) / 8 = ((1 / 4 : ℝ) * (N : ℝ) ^ 2) / (2 * (N : ℝ)) := by
        field_simp [hN_pos.ne']; ring
    _ ≤ (Rat.fareyCard N : ℝ) / (2 * (N : ℝ)) := by
        exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = 1 / (2 * (N : ℝ)) * (Rat.fareyCard N : ℝ) := by ring

/-! ### 2. Chinese Remainder Orthogonality for Sawtooth Integrals -/

private lemma intervalIntegrable_of_measurable_bound (f : ℝ → ℝ) (hm : Measurable f)
    (u v C : ℝ) (hbd : ∀ x ∈ Set.uIcc u v, |f x| ≤ C) : IntervalIntegrable f volume u v := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ max C 0) (Set.uIcc u v) volume :=
    integrableOn_const (by simp)
  have hint : IntegrableOn f (Set.uIcc u v) volume :=
    hconst.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIcc fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)] using
          (hbd x hx).trans (le_max_left C 0))
  exact intervalIntegrable_iff.mpr (hint.mono_set Set.uIoc_subset_uIcc)

private lemma intervalIntegrable_complex_of_measurable_bound (f : ℝ → ℂ) (hm : Measurable f)
    (u v C : ℝ) (hbd : ∀ x ∈ Set.uIcc u v, ‖f x‖ ≤ C) : IntervalIntegrable f volume u v := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ max C 0) (Set.uIcc u v) volume :=
    integrableOn_const (by simp)
  have hint : IntegrableOn f (Set.uIcc u v) volume :=
    hconst.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIcc fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)] using
          (hbd x hx).trans (le_max_left C 0))
  exact intervalIntegrable_iff.mpr (hint.mono_set Set.uIoc_subset_uIcc)

private lemma intervalIntegrable_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (u v : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma intervalIntegral_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (u v : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume u v) :
    ∫ x in u..v, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in u..v, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h_i := hf i (Finset.mem_insert_self i s)
    have h_s : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume u v :=
      intervalIntegrable_sum s f u v fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h_i h_s, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measurable_bernoulli1_mul (a b : ℝ) :
    Measurable (fun x : ℝ ↦ (Int.fract (a * x) - 1 / 2) * (Int.fract (b * x) - 1 / 2)) :=
  ((_root_.measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const).mul
    ((_root_.measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const)

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (A : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 A, f j = ∑ k ∈ Finset.range A, f (k + 1) := by
  induction A with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

private lemma sum_Icc_two_eq_sum_range {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ u ∈ Finset.Icc 2 (m + 1), f u = ∑ k ∈ Finset.range m, f (k + 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

private lemma intervalIntegrable_bernoulli1_mul (a b u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (Int.fract (a * x) - 1 / 2) * (Int.fract (b * x) - 1 / 2))
      volume u v := by
  refine intervalIntegrable_of_measurable_bound _ (measurable_bernoulli1_mul a b) u v 1 fun x _ ↦ ?_
  rw [abs_mul]
  have hB : ∀ t : ℝ, |Int.fract t - 1 / 2| ≤ 1 / 2 := fun t ↦ by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  nlinarith [abs_nonneg (Int.fract (a * x) - 1 / 2), abs_nonneg (Int.fract (b * x) - 1 / 2),
    hB (a * x), hB (b * x)]

private lemma intervalIntegral_fract_mul_add_periodic (a b : ℕ) :
    ∀ g : ℕ, (∫ t in (0 : ℝ)..(g : ℝ),
        (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) =
      (g : ℝ) * (∫ t in (0 : ℝ)..1,
        (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) := by
  intro g
  induction g with
  | zero => simp
  | succ k ih =>
    have hsplit : ∫ t in (0 : ℝ)..((k + 1 : ℕ) : ℝ),
        (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2) =
        (∫ t in (0 : ℝ)..(k : ℝ),
          (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) +
        (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_bernoulli1_mul a b 0 k)
        (intervalIntegrable_bernoulli1_mul a b k (k + 1 : ℕ))).symm
    have hshift : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2) =
        ∫ u in (0 : ℝ)..1,
          (Int.fract ((a : ℝ) * u) - 1 / 2) * (Int.fract ((b : ℝ) * u) - 1 / 2) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2))
        (k : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [zero_add, add_comm (1 : ℝ) (k : ℝ), ← Nat.cast_succ] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have ha : Int.fract ((a : ℝ) * (u + (k : ℝ))) = Int.fract ((a : ℝ) * u) := by
        rw [mul_add, ← Nat.cast_mul, Int.fract_add_natCast]
      have hb : Int.fract ((b : ℝ) * (u + (k : ℝ))) = Int.fract ((b : ℝ) * u) := by
        rw [mul_add, ← Nat.cast_mul, Int.fract_add_natCast]
      rw [ha, hb]
    rw [hsplit, ih, hshift]
    push_cast; ring

private lemma crt_mod_bijection {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∀ p ∈ (Finset.range b ×ˢ Finset.range a),
      ∃! m ∈ Finset.range (a * b), m % b = p.1 ∧ m % a = p.2 := by
  have hinj : Set.InjOn (fun m : ℕ ↦ (m % b, m % a)) (Finset.range (a * b)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
    simp only [Prod.mk.injEq] at heq
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · exact (this hm₂ hm₁ ⟨heq.1.symm, heq.2.symm⟩ (by omega)).symm
    have hmod_b : m₁ ≡ m₂ [MOD b] := heq.1
    have hmod_a : m₁ ≡ m₂ [MOD a] := heq.2
    have hdvd_b : b ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmod_b
    have hdvd_a : a ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmod_a
    have hdvd_ab : a * b ∣ m₂ - m₁ := hcop.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_b
    have hlt : m₂ - m₁ < a * b := by omega
    have hzero : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ab hlt
    omega
  have hmap : (Finset.range (a * b)).image (fun m : ℕ ↦ (m % b, m % a)) =
      Finset.range b ×ˢ Finset.range a := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hb),
        Finset.mem_range.mpr (Nat.mod_lt m ha)⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_product,
        Finset.card_range, Finset.card_range, mul_comm b a]
  intro p hp
  rw [← hmap, Finset.mem_image] at hp
  rcases hp with ⟨m, hm, hmp⟩
  exact ⟨m, ⟨hm, Prod.ext_iff.mp hmp⟩, fun m' ⟨hm', hm'p⟩ ↦
    hinj hm' hm (Prod.ext hm'p.1 hm'p.2 |>.trans hmp.symm)⟩

private lemma integral_bernoulli1_mul_bernoulli1_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ∫ x in (0 : ℝ)..1, (Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2) =
      1 / (12 * (a : ℝ) * (b : ℝ)) := by
  let M : ℕ := a * b
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hM_pos : 0 < M := Nat.mul_pos ha hb
  have hMR_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  let f : ℝ → ℝ := fun x ↦ (Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2)
  have hpart : ∫ x in (0 : ℝ)..1, f x =
      ∑ m ∈ Finset.range M, ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f)
      (a := fun k : ℕ ↦ (k : ℝ) / M) (n := M) fun k _ ↦
        intervalIntegrable_bernoulli1_mul a b ((k : ℝ) / M) (((k + 1 : ℕ) : ℝ) / M)
    simp only [Nat.cast_zero, zero_div, div_self hMR_pos.ne'] at hsum
    exact hsum.symm
  let c : ℕ → ℝ := fun u ↦ (u + 1 / 2 : ℝ) / b - 1 / 2
  let d : ℕ → ℝ := fun v ↦ (v + 1 / 2 : ℝ) / a - 1 / 2
  have hpiece : ∀ m : ℕ,
      ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x =
        (M : ℝ)⁻¹ * (c (m % b) * d (m % a) + 1 / (12 * (a : ℝ) * (b : ℝ))) := by
    intro m
    have hsub1 : ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x =
        (M : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, f (((m : ℝ) + t) / M) := by
      have hdiv := intervalIntegral.integral_comp_div f hMR_pos.ne' (a := (m : ℝ))
        (b := ((m + 1 : ℕ) : ℝ))
      have hadd := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ f (x / M)) (m : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      have hadd1 : (m : ℝ) + (1 : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [add_zero, hadd1] at hadd
      rw [smul_eq_mul] at hdiv
      have hlin : ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x =
          (M : ℝ)⁻¹ * ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f (u / M) := by
        calc ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x
            = (M : ℝ)⁻¹ * ((M : ℝ) * ∫ x in ((m : ℝ) / M)..(((m + 1 : ℕ) : ℝ) / M), f x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hMR_pos.ne', one_mul]
          _ = (M : ℝ)⁻¹ * ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), f (u / M) := by rw [← hdiv]
      rw [hlin, ← hadd]
    rw [hsub1]; congr 1
    have hint_f : ∫ t in (0 : ℝ)..1, f (((m : ℝ) + t) / M) =
        ∫ t in Set.Ioo (0 : ℝ) 1, f (((m : ℝ) + t) / M) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    let poly : ℝ → ℝ := fun t ↦
      (c (m % b) + (t - 1 / 2) / b) * (d (m % a) + (t - 1 / 2) / a)
    have hcongr_Ioo : ∫ t in Set.Ioo (0 : ℝ) 1, f (((m : ℝ) + t) / M) =
        ∫ t in Set.Ioo (0 : ℝ) 1, poly t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hm_b : ((m : ℝ) + t) / M * a = ((m / b : ℕ) : ℝ) + ((m % b : ℕ) + t) / b := by
        have hm_div : m = b * (m / b) + m % b := (Nat.div_add_mod m b).symm
        have hM_eq : (M : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast rfl
        have hmR : (m : ℝ) = (b : ℝ) * ((m / b : ℕ) : ℝ) + ((m % b : ℕ) : ℝ) := by
          exact_mod_cast hm_div
        rw [hM_eq, hmR]
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hm_a : ((m : ℝ) + t) / M * b = ((m / a : ℕ) : ℝ) + ((m % a : ℕ) + t) / a := by
        have hm_div : m = a * (m / a) + m % a := (Nat.div_add_mod m a).symm
        have hM_eq : (M : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast rfl
        have hmR : (m : ℝ) = (a : ℝ) * ((m / a : ℕ) : ℝ) + ((m % a : ℕ) : ℝ) := by
          exact_mod_cast hm_div
        rw [hM_eq, hmR]
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      have hmodb_lt : ((m % b : ℕ) : ℝ) + t < b := by
        have h1 : m % b + 1 ≤ b := Nat.mod_lt m hb
        have h1R : ((m % b : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast h1
        linarith [ht.2]
      have hmoda_lt : ((m % a : ℕ) : ℝ) + t < a := by
        have h1 : m % a + 1 ≤ a := Nat.mod_lt m ha
        have h1R : ((m % a : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast h1
        linarith [ht.2]
      have hfa : Int.fract ((a : ℝ) * (((m : ℝ) + t) / M)) = ((m % b : ℕ) + t) / b := by
        rw [mul_comm (a : ℝ), hm_b, add_comm ((m / b : ℕ) : ℝ), Int.fract_add_natCast]
        exact Int.fract_eq_self.mpr ⟨by positivity [ht.1], (div_lt_one hb_pos).mpr hmodb_lt⟩
      have hfb : Int.fract ((b : ℝ) * (((m : ℝ) + t) / M)) = ((m % a : ℕ) + t) / a := by
        rw [mul_comm (b : ℝ), hm_a, add_comm ((m / a : ℕ) : ℝ), Int.fract_add_natCast]
        exact Int.fract_eq_self.mpr ⟨by positivity [ht.1], (div_lt_one ha_pos).mpr hmoda_lt⟩
      dsimp only [f, poly, c, d]
      rw [hfa, hfb]
      ring
    have hint_poly : ∫ t in Set.Ioo (0 : ℝ) 1, poly t = ∫ t in (0 : ℝ)..1, poly t := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hint_f, hcongr_Ioo, hint_poly]
    have hpoly_expand : ∀ t : ℝ, poly t =
        c (m % b) * d (m % a) +
          (c (m % b) / a + d (m % a) / b) * (t - 1 / 2) +
          ((t - 1 / 2) ^ 2) / ((a : ℝ) * (b : ℝ)) := fun t ↦ by
      dsimp only [poly]; ring
    simp_rw [hpoly_expand]
    have h0 : ∫ _t in (0 : ℝ)..1, (c (m % b) * d (m % a)) = c (m % b) * d (m % a) := by simp
    have h1 : ∫ t in (0 : ℝ)..1, (c (m % b) / a + d (m % a) / b) * (t - 1 / 2) = 0 := by
      have hlin : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) = 0 := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s / 2) (t - 1 / 2) t := fun t _ ↦ by
          have hs := ((hasDerivAt_pow 2 t).div_const 2).fun_sub ((hasDerivAt_id t).div_const 2)
          simpa [show (2 * t) / 2 - 1 / 2 = t - 1 / 2 by ring] using hs
        have hcont : Continuous fun t : ℝ ↦ t - 1 / 2 := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
        norm_num
      rw [intervalIntegral.integral_const_mul, hlin, mul_zero]
    have h2 : ∫ t in (0 : ℝ)..1, ((t - 1 / 2) ^ 2) / ((a : ℝ) * (b : ℝ)) =
        1 / (12 * (a : ℝ) * (b : ℝ)) := by
      have hsq : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) ^ 2 = (1 / 12 : ℝ) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦ by
          have hs := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
          simpa using ((hs.pow 3).div_const (3 : ℝ))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2) ^ 2).intervalIntegrable 0 1)]
        norm_num
      rw [intervalIntegral.integral_div, hsq]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ c (m % b) * d (m % a)) volume 0 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (c (m % b) / a + d (m % a) / b) * (t - 1 / 2))
        volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (c (m % b) / a + d (m % a) / b) * (t - 1 / 2)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ ((t - 1 / 2) ^ 2) / ((a : ℝ) * (b : ℝ)))
        volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((t - 1 / 2) ^ 2) / ((a : ℝ) * (b : ℝ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, h0, h1, h2, add_zero]
  rw [hpart]
  simp_rw [hpiece]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hcrt : ∑ m ∈ Finset.range M, c (m % b) * d (m % a) =
      ∑ p ∈ Finset.range b ×ˢ Finset.range a, c p.1 * d p.2 := by
    refine Finset.sum_nbij (fun m ↦ (m % b, m % a))
      (fun m _ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt m hb), Finset.mem_range.mpr (Nat.mod_lt m ha)⟩)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        have h1 := crt_mod_bijection ha hb hcop (m₁ % b, m₁ % a)
          (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt m₁ hb), Finset.mem_range.mpr (Nat.mod_lt m₁ ha)⟩)
        have h1m : m₁ = h1.choose :=
          h1.choose_spec.2 m₁ ⟨Finset.mem_coe.mp hm₁, rfl, rfl⟩
        have h2m : m₂ = h1.choose :=
          h1.choose_spec.2 m₂ ⟨Finset.mem_coe.mp hm₂,
            (Prod.ext_iff.mp heq).1.symm, (Prod.ext_iff.mp heq).2.symm⟩
        exact h1m.trans h2m.symm)
      (fun p hp ↦ by
        rcases crt_mod_bijection ha hb hcop p (Finset.mem_coe.mp hp) with ⟨m, hm, _⟩
        exact ⟨m, hm.1, Prod.ext hm.2.1 hm.2.2⟩)
      (fun _ _ ↦ rfl)
  have hsum_c : ∑ u ∈ Finset.range b, c u = 0 := by
    have hnat : 2 * ∑ u ∈ Finset.range b, u = b * (b - 1) := by
      simpa [mul_comm] using (Finset.sum_range_id_mul_two b)
    have hR : ∑ u ∈ Finset.range b, (u : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
      have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb, Nat.cast_one]
      have h1 : (2 : ℝ) * ∑ u ∈ Finset.range b, (u : ℝ) = ((2 * ∑ u ∈ Finset.range b, u : ℕ) : ℝ) := by
        push_cast; rfl
      linarith [show (2 : ℝ) * ∑ u ∈ Finset.range b, (u : ℝ) = (b : ℝ) * ((b : ℝ) - 1) by
        rw [h1, hnat, Nat.cast_mul, hsub]]
    calc ∑ u ∈ Finset.range b, ((u + 1 / 2 : ℝ) / b - 1 / 2)
        = ∑ u ∈ Finset.range b, ((u : ℝ) / b + (1 / (2 * (b : ℝ)) - 1 / 2)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_; ring
      _ = (∑ u ∈ Finset.range b, (u : ℝ)) / b + (b : ℝ) * (1 / (2 * (b : ℝ)) - 1 / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = ((b : ℝ) * ((b : ℝ) - 1) / 2) / b + (1 / 2 - (b : ℝ) / 2) := by
          rw [hR]; field_simp [hb_pos.ne']
      _ = 0 := by field_simp [hb_pos.ne']; ring
  have hsum_d : ∑ v ∈ Finset.range a, d v = 0 := by
    have hnat : 2 * ∑ v ∈ Finset.range a, v = a * (a - 1) := by
      simpa [mul_comm] using (Finset.sum_range_id_mul_two a)
    have hR : ∑ v ∈ Finset.range a, (v : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
      have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
      have h1 : (2 : ℝ) * ∑ v ∈ Finset.range a, (v : ℝ) = ((2 * ∑ v ∈ Finset.range a, v : ℕ) : ℝ) := by
        push_cast; rfl
      linarith [show (2 : ℝ) * ∑ v ∈ Finset.range a, (v : ℝ) = (a : ℝ) * ((a : ℝ) - 1) by
        rw [h1, hnat, Nat.cast_mul, hsub]]
    calc ∑ v ∈ Finset.range a, ((v + 1 / 2 : ℝ) / a - 1 / 2)
        = ∑ v ∈ Finset.range a, ((v : ℝ) / a + (1 / (2 * (a : ℝ)) - 1 / 2)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_; ring
      _ = (∑ v ∈ Finset.range a, (v : ℝ)) / a + (a : ℝ) * (1 / (2 * (a : ℝ)) - 1 / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = ((a : ℝ) * ((a : ℝ) - 1) / 2) / a + (1 / 2 - (a : ℝ) / 2) := by
          rw [hR]; field_simp [ha_pos.ne']
      _ = 0 := by field_simp [ha_pos.ne']; ring
  have hcrt0 : ∑ m ∈ Finset.range M, c (m % b) * d (m % a) = 0 := by
    rw [hcrt, Finset.sum_product, ← Finset.sum_mul_sum, hsum_c, zero_mul]
  rw [hcrt0, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hMR_pos.ne', one_mul]

/-- **CRT Bernoulli integral**: for all integers `a, b ≥ 1`,
`∫₀¹ ({ax} - 1/2)({bx} - 1/2) dx = gcd(a, b)² / (12 a b)`. -/
theorem integral_bernoulli1_mul_bernoulli1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ x in (0 : ℝ)..1, (Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2) =
      (Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)) := by
  let g : ℕ := Nat.gcd a b
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left b ha
  let a' : ℕ := a / g
  let b' : ℕ := b / g
  have ha_eq : a = g * a' := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have hb_eq : b = g * b' := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have ha' : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hb' : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg
  have hscale :
      ∫ x in (0 : ℝ)..1,
        (Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2) =
      ∫ t in (0 : ℝ)..1,
        (Int.fract ((a' : ℝ) * t) - 1 / 2) * (Int.fract ((b' : ℝ) * t) - 1 / 2) := by
    have hmul :
        ∫ x in (0 : ℝ)..1,
          (Int.fract ((a' : ℝ) * ((g : ℝ) * x)) - 1 / 2) *
            (Int.fract ((b' : ℝ) * ((g : ℝ) * x)) - 1 / 2) =
        (g : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(g : ℝ),
          (Int.fract ((a' : ℝ) * t) - 1 / 2) * (Int.fract ((b' : ℝ) * t) - 1 / 2) := by
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ (Int.fract ((a' : ℝ) * t) - 1 / 2) * (Int.fract ((b' : ℝ) * t) - 1 / 2))
        hg_pos.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
      simpa only [mul_zero, mul_one, smul_eq_mul] using h1
    have hrw : ∀ x : ℝ, (a : ℝ) * x = (a' : ℝ) * ((g : ℝ) * x) ∧
        (b : ℝ) * x = (b' : ℝ) * ((g : ℝ) * x) := fun x ↦ by
      have haR : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
      have hbR : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
      rw [haR, hbR]; constructor <;> ring
    simp_rw [fun x ↦ (hrw x).1, fun x ↦ (hrw x).2]
    rw [hmul, intervalIntegral_fract_mul_add_periodic a' b' g, ← mul_assoc,
      inv_mul_cancel₀ hg_pos.ne', one_mul]
  rw [hscale, integral_bernoulli1_mul_bernoulli1_coprime ha' hb' hcop]
  have haR : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq
  have hbR : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
  rw [haR, hbR]
  dsimp only [g]
  field_simp [hg_pos.ne']

/-! ### 3. Piecewise Linear Discrepancy Integrals and Franel's Identity -/

private lemma fareyCount_eq_of_Ico {N k : ℕ} (hN : 1 ≤ N) (hk : k < Rat.fareyCard N)
    {x : ℝ} (hx0 : (Rat.fareyElem N k : ℝ) ≤ x) (hx1 : x < (Rat.fareyElem N (k + 1) : ℝ)) :
    Rat.fareyCount N x = k := by
  rw [Rat.fareyCount_def]
  refine Eq.trans ?_ (by simp : (Finset.Icc 1 k).card = k)
  symm
  have hk_le : k ≤ Rat.fareyCard N := hk.le
  have hk1_le : k + 1 ≤ Rat.fareyCard N := hk
  refine Finset.card_bij (fun j _ ↦ Rat.fareyElem N j) (fun j hj ↦ ?_)
    (fun a ha b hb hab ↦ ?_) (fun r hr ↦ ?_)
  · simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter]
    have hj_le : j ≤ Rat.fareyCard N := hj.2.trans hk_le
    refine ⟨Rat.fareyElem_mem_fareyFinset hN hj_le, ?_, ?_⟩
    · rw [← Rat.fareyElem_zero N]
      exact (Rat.strictMonoOn_fareyElem hN) (by simp) hj_le hj.1
    · have hle : (Rat.fareyElem N j : ℝ) ≤ (Rat.fareyElem N k : ℝ) :=
        Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hj_le hk_le hj.2)
      exact hle.trans hx0
  · simp only [Finset.mem_Icc] at ha hb
    exact (Rat.strictMonoOn_fareyElem hN).injOn (ha.2.trans hk_le) (hb.2.trans hk_le) hab
  · simp only [Finset.mem_filter] at hr
    rcases List.mem_iff_getElem.mp (Rat.mem_fareyList.mpr hr.1) with ⟨j, hj_lt, rfl⟩
    have hj_le : j ≤ Rat.fareyCard N := by
      have hlen : (Rat.fareyList N).length = Rat.fareyCard N + 1 :=
        Rat.length_fareyList_eq_add_one hN
      omega
    have hj_elem : (Rat.fareyList N)[j] = Rat.fareyElem N j := by
      have hsome := Rat.getElem?_fareyList_eq_some_fareyElem hj_lt
      rw [List.getElem?_eq_getElem hj_lt] at hsome
      exact Option.some.inj hsome
    rw [hj_elem] at hr
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Rat.fareyElem_zero] at hr
    have hjk : j ≤ k := by
      by_contra hgt
      have hlt : k + 1 ≤ j := by omega
      have hle : (Rat.fareyElem N (k + 1) : ℝ) ≤ (Rat.fareyElem N j : ℝ) :=
        Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk1_le hj_le hlt)
      linarith [hr.2.2]
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, hj_elem.symm⟩

private lemma fareyDiscrepancy_eq_on_Ioo {N k : ℕ} (hN : 1 ≤ N) (hk : k < Rat.fareyCard N)
    {x : ℝ} (hx : x ∈ Set.Ioo (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ)) :
    Rat.fareyDiscrepancy N x = (k : ℝ) - (Rat.fareyCard N : ℝ) * x := by
  rw [Rat.fareyDiscrepancy_def, fareyCount_eq_of_Ico hN hk hx.1.le hx.2, fareyCount_one_eq_fareyCard]
  ring

private lemma measurable_fareyDiscrepancy (N : ℕ) : Measurable (Rat.fareyDiscrepancy N) := by
  have hD : Rat.fareyDiscrepancy N = fun x : ℝ ↦
      (Rat.fareyCount N x : ℝ) - x * (Rat.fareyCount N 1 : ℝ) :=
    funext fun x ↦ Rat.fareyDiscrepancy_def N x
  rw [hD]
  have hc : Measurable (fun x : ℝ ↦ (Rat.fareyCount N x : ℝ)) := by
    have hmono : Monotone (fun x : ℝ ↦ (Rat.fareyCount N x : ℝ)) := fun x y hxy ↦ by
      dsimp only
      exact_mod_cast Rat.fareyCount_mono_right N hxy
    exact hmono.measurable
  exact hc.sub (measurable_id.mul measurable_const)

private lemma abs_fareyDiscrepancy_le (N : ℕ) (x : ℝ) :
    |Rat.fareyDiscrepancy N x| ≤ (Rat.fareyCard N : ℝ) + |x| * (Rat.fareyCard N : ℝ) := by
  rw [Rat.fareyDiscrepancy_def, fareyCount_one_eq_fareyCard]
  have hcount_le : Rat.fareyCount N x ≤ Rat.fareyCard N := by
    rw [Rat.fareyCount_def, ← fareyCount_one_eq_fareyCard N,
      Rat.fareyCount_eq_card_fareyFinset_sdiff_zero N le_rfl]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hr ⊢
    exact ⟨hr.1, hr.2.1.ne'⟩
  have hle1 : (Rat.fareyCount N x : ℝ) ≤ (Rat.fareyCard N : ℝ) := by exact_mod_cast hcount_le
  have hx_le : |x * (Rat.fareyCard N : ℝ)| = |x| * (Rat.fareyCard N : ℝ) := by
    rw [abs_mul]
    congr 1
    exact abs_of_nonneg (Nat.cast_nonneg _)
  calc |(Rat.fareyCount N x : ℝ) - x * (Rat.fareyCard N : ℝ)|
      ≤ |(Rat.fareyCount N x : ℝ)| + |x * (Rat.fareyCard N : ℝ)| := abs_sub _ _
    _ = (Rat.fareyCount N x : ℝ) + |x| * (Rat.fareyCard N : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), hx_le]
    _ ≤ (Rat.fareyCard N : ℝ) + |x| * (Rat.fareyCard N : ℝ) := by gcongr

private lemma intervalIntegrable_fareyDiscrepancy (N : ℕ) (u v : ℝ) :
    IntervalIntegrable (Rat.fareyDiscrepancy N) volume u v := by
  refine intervalIntegrable_of_measurable_bound (Rat.fareyDiscrepancy N)
    (measurable_fareyDiscrepancy N) u v
    ((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) fun x hx ↦ ?_
  have hx_abs : |x| ≤ max |u| |v| := by
    rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
        by linarith [le_abs_self v, le_max_right |u| |v|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
        by linarith [le_abs_self u, le_max_left |u| |v|]⟩
  exact (abs_fareyDiscrepancy_le N x).trans (by gcongr)

private lemma intervalIntegrable_fareyDiscrepancy_abs (N : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Rat.fareyDiscrepancy N x|) volume u v := by
  refine intervalIntegrable_of_measurable_bound (fun x : ℝ ↦ |Rat.fareyDiscrepancy N x|)
    (continuous_abs.measurable.comp (measurable_fareyDiscrepancy N)) u v
    ((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) fun x hx ↦ ?_
  rw [abs_abs]
  have hx_abs : |x| ≤ max |u| |v| := by
    rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
        by linarith [le_abs_self v, le_max_right |u| |v|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
        by linarith [le_abs_self u, le_max_left |u| |v|]⟩
  exact (abs_fareyDiscrepancy_le N x).trans (by gcongr)

private lemma intervalIntegrable_fareyDiscrepancy_sq (N : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x) ^ 2) volume u v := by
  refine intervalIntegrable_of_measurable_bound (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x) ^ 2)
    (Measurable.pow_const (measurable_fareyDiscrepancy N) 2) u v
    (((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) ^ 2) fun x hx ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have hx_abs : |x| ≤ max |u| |v| := by
    rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
        by linarith [le_abs_self v, le_max_right |u| |v|]⟩
    · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
        by linarith [le_abs_self u, le_max_left |u| |v|]⟩
  have hbd : |Rat.fareyDiscrepancy N x| ≤ (Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ) :=
    (abs_fareyDiscrepancy_le N x).trans (by gcongr)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2

private lemma intervalIntegrable_const_mul_bernoulli1 (c : ℝ) (a b : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ c * ((Int.fract ((a : ℝ) * x) - 1 / 2) *
      (Int.fract ((b : ℝ) * x) - 1 / 2))) volume u v := by
  refine intervalIntegrable_of_measurable_bound _
    (measurable_const.mul (measurable_bernoulli1_mul a b)) u v |c| fun x _ ↦ ?_
  change |c * ((Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2))| ≤ |c|
  rw [abs_mul]
  have hB : ∀ t : ℝ, |Int.fract t - 1 / 2| ≤ 1 / 2 := fun t ↦ by
    rw [abs_le]; constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have h1 : |(Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Int.fract ((a : ℝ) * x) - 1 / 2),
      abs_nonneg (Int.fract ((b : ℝ) * x) - 1 / 2), hB ((a : ℝ) * x), hB ((b : ℝ) * x)]
  simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private lemma sum_fareyElem_eq {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 (Rat.fareyCard N), (Rat.fareyElem N j : ℝ) =
      ((Rat.fareyCard N : ℝ) + 1) / 2 := by
  let A : ℕ := Rat.fareyCard N
  have hsum : ∑ r ∈ Rat.fareyFinset N, (r : ℝ) = ((Rat.fareyFinset N).card : ℝ) / 2 := by
    have hq := congrArg (Rat.cast (K := ℝ)) (Rat.sum_fareyFinset N)
    simpa using hq
  rw [Rat.card_fareyFinset_eq_add_one hN, Nat.cast_add, Nat.cast_one] at hsum
  have hbij : ∑ j ∈ Finset.Icc 0 A, (Rat.fareyElem N j : ℝ) =
      ∑ r ∈ Rat.fareyFinset N, (r : ℝ) := by
    refine Finset.sum_nbij (fun j ↦ Rat.fareyElem N j) (fun j hj ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · exact Rat.fareyElem_mem_fareyFinset hN (Finset.mem_Icc.mp hj).2
    · exact (Rat.strictMonoOn_fareyElem hN).injOn (Finset.mem_Icc.mp ha).2
        (Finset.mem_Icc.mp hb).2 hab
    · rcases List.mem_iff_getElem.mp (Rat.mem_fareyList.mpr hr) with ⟨k, hk_lt, rfl⟩
      have hk_le : k ≤ A := by
        have hlen := Rat.length_fareyList_eq_add_one hN
        omega
      have hk_elem : (Rat.fareyList N)[k] = Rat.fareyElem N k := by
        have hsome := Rat.getElem?_fareyList_eq_some_fareyElem hk_lt
        rw [List.getElem?_eq_getElem hk_lt] at hsome
        exact Option.some.inj hsome
      exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk_le⟩, hk_elem.symm⟩
  have hsplit : ∑ j ∈ Finset.Icc 0 A, (Rat.fareyElem N j : ℝ) =
      (Rat.fareyElem N 0 : ℝ) + ∑ j ∈ Finset.Icc 1 A, (Rat.fareyElem N j : ℝ) := by
    have hIcc_ins : Finset.Icc 0 A = insert 0 (Finset.Icc 1 A) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_ins, Finset.sum_insert (by simp)]
  rw [Rat.fareyElem_zero, Rat.cast_zero, zero_add] at hsplit
  linarith [hbij, hsum, hsplit]

/-- **Mean of Farey discrepancy**: for every `N ≥ 1`, `∫₀¹ D_N(x) dx = -1/2`. -/
theorem integral_fareyDiscrepancy {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, Rat.fareyDiscrepancy N x = -(1 / 2 : ℝ) := by
  let A : ℕ := Rat.fareyCard N
  have hpart : ∫ x in (0 : ℝ)..1, Rat.fareyDiscrepancy N x =
      ∑ k ∈ Finset.range A,
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ), Rat.fareyDiscrepancy N x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := Rat.fareyDiscrepancy N) (a := fun k : ℕ ↦ (Rat.fareyElem N k : ℝ)) (n := A)
      fun k _ ↦ intervalIntegrable_fareyDiscrepancy N _ _
    dsimp only [A] at hsum
    simp only [Rat.fareyElem_zero, Rat.cast_zero, Rat.fareyElem_fareyCard hN, Rat.cast_one] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ), Rat.fareyDiscrepancy N x =
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℝ) - (A : ℝ) * x) := by
    intro k hk
    have hk_lt : k < A := Finset.mem_range.mp hk
    have hle : (Rat.fareyElem N k : ℝ) ≤ (Rat.fareyElem N (k + 1) : ℝ) :=
      Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk_lt.le hk_lt (Nat.le_succ k))
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      fareyDiscrepancy_eq_on_Ioo hN hk_lt hx
  have hpiece_eval : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ), ((k : ℝ) - (A : ℝ) * x) =
        (k : ℝ) * ((Rat.fareyElem N (k + 1) : ℝ) - (Rat.fareyElem N k : ℝ)) -
          (A : ℝ) / 2 * ((Rat.fareyElem N (k + 1) : ℝ) ^ 2 - (Rat.fareyElem N k : ℝ) ^ 2) := by
    intro k _
    have hd : ∀ x ∈ Set.uIcc (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ),
        HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t - (A : ℝ) / 2 * t ^ 2) ((k : ℝ) - (A : ℝ) * x) x :=
      fun x _ ↦ by
        have h1 := (hasDerivAt_id x).const_mul (k : ℝ)
        have h2 := ((hasDerivAt_pow 2 x).const_mul ((A : ℝ) / 2))
        simpa [mul_one, show (A : ℝ) / 2 * (2 * x) = (A : ℝ) * x by ring] using h1.fun_sub h2
    have hcont : Continuous (fun x : ℝ ↦ (k : ℝ) - (A : ℝ) * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    ring
  rw [hpart, Finset.sum_congr rfl fun k hk ↦ (hpiece k hk).trans (hpiece_eval k hk),
    Finset.sum_sub_distrib]
  have htel2 : ∑ k ∈ Finset.range A,
      (A : ℝ) / 2 * ((Rat.fareyElem N (k + 1) : ℝ) ^ 2 - (Rat.fareyElem N k : ℝ) ^ 2) =
      (A : ℝ) / 2 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ ↦ (Rat.fareyElem N k : ℝ) ^ 2)]
    dsimp only [A]
    simp [Rat.fareyElem_zero, Rat.fareyElem_fareyCard hN]
  have htel1 : ∑ k ∈ Finset.range A,
      (k : ℝ) * ((Rat.fareyElem N (k + 1) : ℝ) - (Rat.fareyElem N k : ℝ)) =
      (A : ℝ) - ∑ j ∈ Finset.Icc 1 A, (Rat.fareyElem N j : ℝ) := by
    have hsplit : ∑ k ∈ Finset.range A,
        (k : ℝ) * ((Rat.fareyElem N (k + 1) : ℝ) - (Rat.fareyElem N k : ℝ)) =
        ∑ k ∈ Finset.range A,
          (((k + 1 : ℕ) : ℝ) * (Rat.fareyElem N (k + 1) : ℝ) -
            (k : ℝ) * (Rat.fareyElem N k : ℝ)) -
        ∑ k ∈ Finset.range A, (Rat.fareyElem N (k + 1) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hsplit, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) * (Rat.fareyElem N k : ℝ)),
      Nat.cast_zero, zero_mul, sub_zero]
    have hA1 : Rat.fareyElem N A = 1 := by dsimp only [A]; exact Rat.fareyElem_fareyCard hN
    rw [hA1, Rat.cast_one, mul_one]
    congr 1
    exact (sum_Icc_one_eq_sum_range A fun j ↦ (Rat.fareyElem N j : ℝ)).symm
  rw [htel1, htel2, sum_fareyElem_eq hN]
  ring

/-- **Continuous `L^2`–discrete `L^2` Farey identity (Mikolás 1949)**:
`∫₀¹ D_N(x)^2 dx = A_N * ∑_{i=1}^{A_N} (r_i - i/A_N)^2 + 1/3`. -/
theorem fareyContL2_eq_fareyCard_mul_fareyL2Sum_add {N : ℕ} (hN : 1 ≤ N) :
    fareyContL2 N = (Rat.fareyCard N : ℝ) * fareyL2Sum N + 1 / 3 := by
  let A : ℕ := Rat.fareyCard N
  have hA_pos : (0 : ℝ) < A := by exact_mod_cast Rat.fareyCard_pos hN
  rw [fareyContL2]
  have hpart : ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x) ^ 2 =
      ∑ k ∈ Finset.range A,
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          (Rat.fareyDiscrepancy N x) ^ 2 := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x ↦ (Rat.fareyDiscrepancy N x) ^ 2)
      (a := fun k : ℕ ↦ (Rat.fareyElem N k : ℝ)) (n := A)
      fun k _ ↦ intervalIntegrable_fareyDiscrepancy_sq N _ _
    dsimp only [A] at hsum
    simp only [Rat.fareyElem_zero, Rat.cast_zero, Rat.fareyElem_fareyCard hN, Rat.cast_one] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ), (Rat.fareyDiscrepancy N x) ^ 2 =
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℝ) - (A : ℝ) * x) ^ 2 := by
    intro k hk
    have hk_lt : k < A := Finset.mem_range.mp hk
    have hle : (Rat.fareyElem N k : ℝ) ≤ (Rat.fareyElem N (k + 1) : ℝ) :=
      Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk_lt.le hk_lt (Nat.le_succ k))
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [fareyDiscrepancy_eq_on_Ioo hN hk_lt hx]
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) - (A : ℝ) * (Rat.fareyElem N k : ℝ)
  have hu0 : u 0 = 0 := by simp [u, Rat.fareyElem_zero]
  have huA : u A = 0 := by
    dsimp only [u, A]
    rw [Rat.fareyElem_fareyCard hN, Rat.cast_one, mul_one, sub_self]
  have hpiece_eval : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℝ) - (A : ℝ) * x) ^ 2 =
        (u k ^ 3 - (u (k + 1) - 1) ^ 3) / (3 * (A : ℝ)) := by
    intro k _
    have hd : ∀ x ∈ Set.uIcc (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(((k : ℝ) - (A : ℝ) * t) ^ 3) / (3 * (A : ℝ)))
          (((k : ℝ) - (A : ℝ) * x) ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) - (A : ℝ) * t) (-(A : ℝ)) x := by
        simpa using (hasDerivAt_const x (k : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (A : ℝ))
      have h2 := ((h1.pow 3).neg).div_const (3 * (A : ℝ))
      refine h2.congr_deriv ?_
      field_simp [hA_pos.ne']
      norm_num; ring
    have hcont : Continuous (fun x : ℝ ↦ ((k : ℝ) - (A : ℝ) * x) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    dsimp only [u]
    have hdiff : ((k : ℝ) - (A : ℝ) * (Rat.fareyElem N (k + 1) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) - (A : ℝ) * (Rat.fareyElem N (k + 1) : ℝ)) - 1 := by
      push_cast; ring
    rw [hdiff]
    ring
  rw [hpart, Finset.sum_congr rfl fun k hk ↦ (hpiece k hk).trans (hpiece_eval k hk),
    ← Finset.sum_div]
  have hshift : ∑ k ∈ Finset.range A, (u k ^ 3 - (u (k + 1) - 1) ^ 3) =
      ∑ j ∈ Finset.Icc 1 A, (u j ^ 3 - (u j - 1) ^ 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ k ∈ Finset.range A, u k ^ 3 = ∑ j ∈ Finset.Icc 1 A, u j ^ 3 := by
      have hrange_ins : Finset.range A = insert 0 (Finset.Ico 1 A) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have hAp : 0 < A := Rat.fareyCard_pos hN
        omega
      have hIcc_ins : Finset.Icc 1 A = insert A (Finset.Ico 1 A) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
        have hAp : 1 ≤ A := Rat.fareyCard_pos hN
        omega
      have hleft : ∑ k ∈ Finset.range A, u k ^ 3 = u 0 ^ 3 + ∑ k ∈ Finset.Ico 1 A, u k ^ 3 := by
        rw [hrange_ins, Finset.sum_insert (by simp)]
      have hright : ∑ j ∈ Finset.Icc 1 A, u j ^ 3 = (∑ k ∈ Finset.Ico 1 A, u k ^ 3) + u A ^ 3 := by
        rw [hIcc_ins, Finset.sum_insert (by simp), add_comm]
      rw [hleft, hright, hu0, huA]
      ring
    have h2 : ∑ k ∈ Finset.range A, (u (k + 1) - 1) ^ 3 =
        ∑ j ∈ Finset.Icc 1 A, (u j - 1) ^ 3 :=
      (sum_Icc_one_eq_sum_range A fun j ↦ (u j - 1) ^ 3).symm
    rw [h1, h2]
  have hcubic : ∑ j ∈ Finset.Icc 1 A, (u j ^ 3 - (u j - 1) ^ 3) =
      3 * ∑ j ∈ Finset.Icc 1 A, u j ^ 2 - 3 * ∑ j ∈ Finset.Icc 1 A, u j + (A : ℝ) := by
    have hterm : ∀ j : ℕ, u j ^ 3 - (u j - 1) ^ 3 = 3 * u j ^ 2 - 3 * u j + 1 := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc]
    simp
  have hsum_u0 : ∑ j ∈ Finset.Icc 1 A, u j = 0 := by
    dsimp only [u]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fareyElem_eq hN]
    have hnat : 2 * ∑ j ∈ Finset.Icc 1 A, j = A * (A + 1) := by
      have h := Finset.sum_range_id_mul_two (A + 1)
      have heq : ∑ i ∈ Finset.range (A + 1), i = ∑ j ∈ Finset.Icc 1 A, j := by
        have hrange_ins : Finset.range (A + 1) = insert 0 (Finset.Icc 1 A) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange_ins, Finset.sum_insert (by simp), zero_add]
      rw [heq, mul_comm] at h
      simpa [Nat.add_sub_cancel, mul_comm] using h
    have hR : ∑ j ∈ Finset.Icc 1 A, (j : ℝ) = (A : ℝ) * ((A : ℝ) + 1) / 2 := by
      have hnatR : ((2 * ∑ j ∈ Finset.Icc 1 A, j : ℕ) : ℝ) = ((A * (A + 1) : ℕ) : ℝ) :=
        congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hnatR
      linarith
    rw [hR]; ring
  have hsum_u2 : ∑ j ∈ Finset.Icc 1 A, u j ^ 2 = (A : ℝ) ^ 2 * fareyL2Sum N := by
    rw [fareyL2Sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hA_ne : (Rat.fareyCard N : ℝ) ≠ 0 := hA_pos.ne'
    have huδ : u j = -(A : ℝ) * fareyDelta N j := by
      dsimp only [u, fareyDelta, A]
      field_simp [hA_ne]
      ring
    rw [huδ]; ring
  rw [hshift, hcubic, hsum_u0, hsum_u2]
  field_simp [hA_pos.ne']
  ring

private lemma bernoulli1_expansion {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Rat.fareyDiscrepancy N x + 1 / 2 =
      - ∑ m ∈ Finset.Icc 1 N, mertens ((N / m : ℕ) : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) := by
  have hdisc := Rat.fareyDiscrepancy_eq_neg_sum_moebius_fract N hx0 hx1
  have hmei_int := _root_.ArithmeticFunction.sum_Icc_moebius_mul_div_eq_one hN
  have hsum_one : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (Int.cast : ℤ → ℝ) hmei_int
  have hhalf : (1 / 2 : ℝ) = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) *
      ∑ _m ∈ Finset.Icc 1 (N / d), (1 / 2 : ℝ) := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
          rw [hsum_one, mul_one]
      _ = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * (((N / d : ℕ) : ℝ) * (1 / 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ∑ _m ∈ Finset.Icc 1 (N / d), (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp [Nat.card_Icc]
  have hcomb : Rat.fareyDiscrepancy N x + 1 / 2 =
      - ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
          (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) := by
    conv_lhs => rw [hdisc, hhalf]
    have hrhs : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
          (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) =
        (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ∑ m ∈ Finset.Icc 1 (N / d), Int.fract ((m : ℝ) * x)) -
        (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ∑ _m ∈ Finset.Icc 1 (N / d), (1 / 2 : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrhs]
    ring
  rw [hcomb]
  congr 1
  have hswap : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
        (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) := by
    have h1 : ∀ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
          (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) =
        ∑ m ∈ Finset.Icc 1 N, if m ≤ N / d
          then (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) else 0 := fun d hd ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext m
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdiv : N / d ≤ N := Nat.div_le_self N d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun hm ↦ ⟨⟨hm.1, hm.2.trans hdiv⟩, hm.2⟩, fun hm ↦ ⟨hm.1.1, hm.2⟩⟩
    have h2 : ∀ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / m),
          (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) =
        ∑ d ∈ Finset.Icc 1 N, if m ≤ N / d
          then (μ d : ℝ) * (Int.fract ((m : ℝ) * x) - 1 / 2) else 0 := fun m hm ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext d
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hdiv : N / m ≤ N := Nat.div_le_self N m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd1, hdm⟩
        have hd_pos : 0 < d := by omega
        refine ⟨⟨hd1, hdm.trans hdiv⟩, (Nat.le_div_iff_mul_le hd_pos).mpr ?_⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hm1).mp hdm
      · rintro ⟨⟨hd1, _⟩, hmd⟩
        refine ⟨hd1, (Nat.le_div_iff_mul_le hm1).mpr ?_⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd1).mp hmd
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, mertens_natCast, mertensNat_def]
  push_cast; rfl

/-- **Franel's (1924) exact `L^2` Farey identity**:
`A_N * ∑_{i=1}^{A_N} (r_i - i/A_N)² = (1/12) * (∑_{a,b=1}^N M(N/a) M(N/b) gcd(a,b)²/(ab) - 1)`. -/
theorem franel_identity {N : ℕ} (hN : 1 ≤ N) :
    (Rat.fareyCard N : ℝ) * fareyL2Sum N =
      (1 / 12 : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
          ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))) - 1) := by
  have hint_expand : ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x + 1 / 2) ^ 2 =
      (Rat.fareyCard N : ℝ) * fareyL2Sum N + 1 / 12 := by
    have hsq : ∀ x : ℝ, (Rat.fareyDiscrepancy N x + 1 / 2) ^ 2 =
        (Rat.fareyDiscrepancy N x) ^ 2 + Rat.fareyDiscrepancy N x + 1 / 4 := fun x ↦ by ring
    simp_rw [hsq]
    have hi1 : IntervalIntegrable (fun x ↦ (Rat.fareyDiscrepancy N x) ^ 2) volume 0 1 :=
      intervalIntegrable_fareyDiscrepancy_sq N 0 1
    have hi2 : IntervalIntegrable (Rat.fareyDiscrepancy N) volume 0 1 :=
      intervalIntegrable_fareyDiscrepancy N 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 1 := intervalIntegrable_const
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, ← fareyContL2,
      fareyContL2_eq_fareyCard_mul_fareyL2Sum_add hN, integral_fareyDiscrepancy hN]
    simp; ring
  have hint_bernoulli : ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x + 1 / 2) ^ 2 =
      (1 / 12 : ℝ) * (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
          ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ)))) := by
    have hcongr : ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x + 1 / 2) ^ 2 =
        ∫ x in (0 : ℝ)..1,
          (- ∑ m ∈ Finset.Icc 1 N, mertens ((N / m : ℕ) : ℝ) *
            (Int.fract ((m : ℝ) * x) - 1 / 2)) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [bernoulli1_expansion hN hx.1.le hx.2]
    have hprod : ∀ x : ℝ,
        (- ∑ m ∈ Finset.Icc 1 N, mertens ((N / m : ℕ) : ℝ) *
          (Int.fract ((m : ℝ) * x) - 1 / 2)) ^ 2 =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
            ((Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2)) := fun x ↦ by
      rw [neg_sq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hcongr]
    simp_rw [hprod]
    have hsum_a : ∀ a ∈ Finset.Icc 1 N, IntervalIntegrable (fun x : ℝ ↦ ∑ b ∈ Finset.Icc 1 N,
        mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
          ((Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2)))
        volume 0 1 := fun a _ ↦ by
      induction (Finset.Icc 1 N) using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        simp_rw [Finset.sum_insert hb]
        exact (intervalIntegrable_const_mul_bernoulli1 _ a b 0 1).add ih
    rw [intervalIntegral_sum (Finset.Icc 1 N) _ 0 1 hsum_a]
    calc ∑ a ∈ Finset.Icc 1 N, ∫ x in (0 : ℝ)..1, ∑ b ∈ Finset.Icc 1 N,
          mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
            ((Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2))
        = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
              ∫ x in (0 : ℝ)..1,
                (Int.fract ((a : ℝ) * x) - 1 / 2) * (Int.fract ((b : ℝ) * x) - 1 / 2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [intervalIntegral_sum (Finset.Icc 1 N) _ 0 1 fun b _ ↦
            intervalIntegrable_const_mul_bernoulli1 _ a b 0 1]
          refine Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
      _ = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
              ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ))) := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
          rw [integral_bernoulli1_mul_bernoulli1 (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1]
      _ = (1 / 12 : ℝ) * ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
              ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  linarith [hint_expand, hint_bernoulli]

/-! ### 4. Ramanujan Sums, Landau's Discrete Bound, and Mikolás's Continuous Bound -/

private lemma sum_Icc_exp_two_pi_I_div_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      if n = 1 then 1 else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hrewrite : ∑ k ∈ Finset.Icc 1 n,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      ∑ k ∈ Finset.range n, ζ ^ k := by
    have hshift : ∑ k ∈ Finset.Icc 1 n, ζ ^ k = ∑ k ∈ Finset.range n, ζ ^ k := by
      have hn_pow : ζ ^ n = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
          field_simp [hnC]
        rw [harg, Complex.exp_two_pi_mul_I]
      have hIcc_ins : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hrange_ins : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h1 : ∑ k ∈ Finset.Icc 1 n, ζ ^ k = (∑ k ∈ Finset.Ico 1 n, ζ ^ k) + ζ ^ n := by
        rw [hIcc_ins, Finset.sum_insert (by simp), add_comm]
      have h2 : ∑ k ∈ Finset.range n, ζ ^ k = ζ ^ 0 + ∑ k ∈ Finset.Ico 1 n, ζ ^ k := by
        rw [hrange_ins, Finset.sum_insert (by simp)]
      rw [h1, h2, hn_pow, pow_zero, add_comm]
    rw [← hshift]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hrewrite]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hargL : 2 * Real.pi * Complex.I / (n : ℂ) =
          ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hargR : (m : ℂ) * (2 * Real.pi * Complex.I) =
          ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have him := congrArg Complex.im (hargL.symm.trans (hm.trans hargR))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one] at him
      have hm_eq : (m : ℝ) = 1 / (n : ℝ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
        field_simp [hnR.ne', hpi] at him ⊢
        linarith
      have hlt : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
        rw [hm_eq]; exact ⟨by positivity, (div_lt_one hnR).mpr (by linarith)⟩
      have hm0 : (0 : ℤ) < m := by exact_mod_cast hlt.1
      have hm1 : m < (1 : ℤ) := by exact_mod_cast hlt.2
      omega
    simp only [hn1, ↓reduceIte]
    rw [geom_sum_eq hζ_ne]
    have hn_pow : ζ ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hnC]
      rw [harg, Complex.exp_two_pi_mul_I]
    rw [hn_pow, sub_self, zero_div]

/-- **Ramanujan sum**: `∑_{1 ≤ a ≤ q, gcd(a,q)=1} exp(2πi a / q) = μ(q)` for `q ≥ 1`. -/
theorem sum_exp_two_pi_I_coprime_div_eq_moebius {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) = (μ q : ℂ) := by
  let c : ℕ → ℂ := fun d ↦
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d),
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ))
  let G : ℕ → ℂ := fun n ↦
    ∑ k ∈ Finset.Icc 1 n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hcG : ∀ n : ℕ, 1 ≤ n → G n = ∑ d ∈ n.divisors, c d := fun n hn ↦ by
    have hdiv_part : ∀ k ∈ Finset.Icc 1 n, ∃ d ∈ n.divisors,
        ∃ a ∈ (Finset.Icc 1 d).filter (fun a ↦ Nat.Coprime a d),
          k = (n / d) * a := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      let g := Nat.gcd k n
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hn
      let d := n / g
      let a := k / g
      have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n)
      have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right k n)) hg_pos
      have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_left k n)) hg_pos
      have ha_le : a ≤ d := Nat.div_le_div_right hk_le
      have hcop : Nat.Coprime a d := Nat.coprime_div_gcd_div_gcd hg_pos
      have hnd : n / d = g :=
        Nat.div_eq_of_eq_mul_right hd_pos (Nat.div_mul_cancel (Nat.gcd_dvd_right k n)).symm
      refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, a,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, hcop⟩, ?_⟩
      rw [hnd]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)).symm
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ (n / p.1) * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun k hk ↦ ?_) fun p hp ↦ ?_
    · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hd_dvd : p.1 ∣ n := hp.1.1
      have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd hn
      have hnd_pos : 0 < n / p.1 := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
      refine ⟨Nat.mul_pos hnd_pos hp.2.1.1, ?_⟩
      calc (n / p.1) * p.2 ≤ (n / p.1) * p.1 := Nat.mul_le_mul_left _ hp.2.1.2
        _ = n := Nat.div_mul_cancel hd_dvd
    · simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter,
        Finset.mem_Icc] at hp₁ hp₂
      have hd₁ : p₁.1 ∣ n := hp₁.1.1
      have hd₂ : p₂.1 ∣ n := hp₂.1.1
      have hcop₁ : Nat.Coprime p₁.2 p₁.1 := hp₁.2.2
      have hcop₂ : Nat.Coprime p₂.2 p₂.1 := hp₂.2.2
      have hgcd₁' : Nat.gcd ((n / p₁.1) * p₁.2) n = n / p₁.1 := by
        conv_lhs => rhs; rw [← Nat.div_mul_cancel hd₁]
        rw [Nat.gcd_mul_left, hcop₁, mul_one]
      have hgcd₂' : Nat.gcd ((n / p₂.1) * p₂.2) n = n / p₂.1 := by
        conv_lhs => rhs; rw [← Nat.div_mul_cancel hd₂]
        rw [Nat.gcd_mul_left, hcop₂, mul_one]
      have heq' : (n / p₁.1) * p₁.2 = (n / p₂.1) * p₂.2 := heq
      have hg_eq : n / p₁.1 = n / p₂.1 := by rw [← hgcd₁', ← hgcd₂', heq']
      have hp1_eq : p₁.1 = p₂.1 := by
        have hp1_mul : (n / p₁.1) * p₁.1 = (n / p₂.1) * p₂.1 := by
          rw [Nat.div_mul_cancel hd₁, Nat.div_mul_cancel hd₂]
        rw [hg_eq] at hp1_mul
        have hpos : 0 < n / p₂.1 := Nat.div_pos (Nat.le_of_dvd hn hd₂)
          (Nat.pos_of_dvd_of_pos hd₂ hn)
        exact Nat.eq_of_mul_eq_mul_left hpos hp1_mul
      have hpos : 0 < n / p₁.1 := Nat.div_pos (Nat.le_of_dvd hn hd₁)
        (Nat.pos_of_dvd_of_pos hd₁ hn)
      have hp2_eq : p₁.2 = p₂.2 :=
        Nat.eq_of_mul_eq_mul_left hpos (by rw [← hp1_eq] at heq'; exact heq')
      exact Sigma.ext hp1_eq (heq_of_eq hp2_eq)
    · rcases hdiv_part k hk with ⟨d, hd, a, ha, rfl⟩
      exact ⟨⟨d, a⟩, Finset.mem_sigma.mpr ⟨hd, ha⟩, rfl⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hd_dvd : p.1 ∣ n := hp.1.1
      have hnd_ne : ((n / p.1 : ℕ) : ℂ) ≠ 0 := by
        have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd hn
        exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos).ne'
      have hn_eq : (n : ℂ) = ((n / p.1 : ℕ) : ℂ) * (p.1 : ℂ) := by
        exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
      congr 1
      rw [hn_eq, Nat.cast_mul]
      field_simp [hnd_ne]
  have hinv := _root_.ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n hn ↦ (hcG n hn).symm) q hq
  change c q = (μ q : ℂ)
  rw [← hinv]
  have hsingle : ∑ x ∈ q.divisorsAntidiagonal, (μ x.1 : ℂ) * G x.2 = (μ q : ℂ) * G 1 := by
    refine Finset.sum_eq_single (q, 1) (fun x hx hne ↦ ?_) (fun hnot ↦ ?_)
    · have hx_eq := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2_ne1 : x.2 ≠ 1 := by
        intro h1
        apply hne
        ext
        · simpa [h1] using hx_eq.1
        · exact h1
      have hx2_pos : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hx_eq; omega
      dsimp only [G]
      rw [sum_Icc_exp_two_pi_I_div_eq hx2_pos]
      simp [hx2_ne1]
    · exfalso; apply hnot
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q, by omega⟩
  have hG1 : G 1 = 1 := by
    dsimp only [G]
    rw [sum_Icc_exp_two_pi_I_div_eq le_rfl]
    simp
  rw [hsingle, hG1, mul_one]

/-- **Exponential sum over the Farey points `(0, 1]`**:
`∑_{j=1}^{A_N} exp(2πi r_j) = M(N)`. -/
theorem sum_exp_two_pi_I_fareyElem_eq_mertens {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 (Rat.fareyCard N),
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) =
      (mertens (N : ℝ) : ℂ) := by
  let A : ℕ := Rat.fareyCard N
  have hsum1 : ∑ j ∈ Finset.Icc 1 A,
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) =
      ∑ r ∈ Rat.fareyFinset N \ {0}, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) := by
    refine Finset.sum_nbij (fun j ↦ Rat.fareyElem N j) (fun j hj ↦ ?_)
      (fun a ha b hb hab ↦ ?_) (fun r hr ↦ ?_) fun _ _ ↦ rfl
    · simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Rat.fareyElem_mem_fareyFinset hN hj.2, ?_⟩
      rw [← Rat.fareyElem_zero N]
      exact ((Rat.strictMonoOn_fareyElem hN) (by simp) hj.2 hj.1).ne'
    · exact (Rat.strictMonoOn_fareyElem hN).injOn (Finset.mem_Icc.mp ha).2
        (Finset.mem_Icc.mp hb).2 hab
    · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hr
      rcases List.mem_iff_getElem.mp (Rat.mem_fareyList.mpr hr.1) with ⟨k, hk_lt, rfl⟩
      have hk_le : k ≤ A := by
        have hlen := Rat.length_fareyList_eq_add_one hN
        omega
      have hk_elem : (Rat.fareyList N)[k] = Rat.fareyElem N k := by
        have hsome := Rat.getElem?_fareyList_eq_some_fareyElem hk_lt
        rw [List.getElem?_eq_getElem hk_lt] at hsome
        exact Option.some.inj hsome
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact hr.2 (by rw [hk_elem, Rat.fareyElem_zero])
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩), hk_elem.symm⟩
  let S := (Finset.Icc 1 N).sigma fun q ↦ (Finset.Icc 1 q).filter fun a ↦ Nat.Coprime a q
  have hsum2 : ∑ r ∈ Rat.fareyFinset N \ {0}, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
      ∑ p ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) / (p.1 : ℂ))) := by
    symm
    refine Finset.sum_nbij (fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r hr ↦ ?_) fun p _ ↦ ?_
    · simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Rat.mem_fareyFinset]
      have hp1_pos : (0 : ℚ) < p.1 := by exact_mod_cast hp.1.1
      have hp2_pos : (0 : ℚ) < p.2 := by exact_mod_cast hp.2.1.1
      have hdiv_pos : (0 : ℚ) < (p.2 : ℚ) / (p.1 : ℚ) := div_pos hp2_pos hp1_pos
      have hdiv_le : (p.2 : ℚ) / (p.1 : ℚ) ≤ 1 :=
        (div_le_one hp1_pos).mpr (by exact_mod_cast hp.2.1.2)
      have hden_le : ((p.2 : ℚ) / (p.1 : ℚ)).den ≤ p.1 := by
        have hq := ((p.2 : ℚ) / (p.1 : ℚ)).num_div_den
        have hmul : (((p.2 : ℚ) / (p.1 : ℚ)).num : ℤ) * (p.1 : ℤ) =
            (p.2 : ℤ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℤ) := by
          have hden_ne : ((((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr ((p.2 : ℚ) / (p.1 : ℚ)).pos.ne'
          have hp1_ne : (p.1 : ℚ) ≠ 0 := hp1_pos.ne'
          have h2 : (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) * (p.1 : ℚ) =
              (p.2 : ℚ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) := by
            calc (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) * (p.1 : ℚ)
                = (((p.2 : ℚ) / (p.1 : ℚ)).num : ℚ) / (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) *
                    (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) * (p.1 : ℚ) := by
                  field_simp [hden_ne]
              _ = ((p.2 : ℚ) / (p.1 : ℚ)) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) * (p.1 : ℚ) := by
                  rw [hq]
              _ = (p.2 : ℚ) * (((p.2 : ℚ) / (p.1 : ℚ)).den : ℚ) := by
                  field_simp [hp1_ne]
          exact_mod_cast h2
        have hdvd : ((p.2 : ℚ) / (p.1 : ℚ)).den ∣ p.1 := by
          have hred := ((p.2 : ℚ) / (p.1 : ℚ)).reduced
          have hmulZ : ((p.2 : ℚ) / (p.1 : ℚ)).den ∣
              ((p.2 : ℚ) / (p.1 : ℚ)).num.natAbs * p.1 := by
            have hmulN : ((p.2 : ℚ) / (p.1 : ℚ)).num.natAbs * p.1 =
                ((p.2 : ℚ) / (p.1 : ℚ)).den * p.2 := by
              have hnum_pos : 0 < ((p.2 : ℚ) / (p.1 : ℚ)).num := Rat.num_pos.mpr hdiv_pos
              zify [Int.natAbs_of_nonneg hnum_pos.le]
              linarith [hmul]
            exact ⟨p.2, hmulN⟩
          exact hred.symm.dvd_of_dvd_mul_left hmulZ
        exact Nat.le_of_dvd hp.1.1 hdvd
      exact ⟨⟨⟨hdiv_pos.le, hdiv_le⟩, hden_le.trans hp.1.2⟩, hdiv_pos.ne'⟩
    · simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_filter] at hp₁ hp₂
      have hp1_pos : (0 : ℚ) < p₁.1 := by exact_mod_cast hp₁.1.1
      have hp2_pos : (0 : ℚ) < p₂.1 := by exact_mod_cast hp₂.1.1
      have heqN : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by
        have heqQ : (p₁.2 : ℚ) * (p₂.1 : ℚ) = (p₂.2 : ℚ) * (p₁.1 : ℚ) := by
          field_simp [hp1_pos.ne', hp2_pos.ne'] at heq ⊢; exact heq
        exact_mod_cast heqQ
      have hd1 : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
      have hd2 : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
      have hq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
      have ha : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₂.1) (by
        simpa [hq] using heqN)
      exact Sigma.ext hq (heq_of_eq ha)
    · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton, Rat.mem_fareyFinset] at hr
      have hr_pos : 0 < r := lt_of_le_of_ne hr.1.1.1 (Ne.symm hr.2)
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have heq : (r.num.toNat : ℚ) / (r.den : ℚ) = r := by
        have h2 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_pos.le
        calc (r.num.toNat : ℚ) / (r.den : ℚ) = (r.num : ℚ) / (r.den : ℚ) := by
              congr 1; exact_mod_cast h2
          _ = r := r.num_div_den
      have hnum_le : r.num.toNat ≤ r.den := by
        have hden_pos : (0 : ℚ) < r.den := by exact_mod_cast r.pos
        have hle : (r.num.toNat : ℚ) ≤ r.den := by
          calc (r.num.toNat : ℚ) = ((r.num.toNat : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by
                field_simp [hden_pos.ne']
            _ = r * (r.den : ℚ) := by rw [heq]
            _ ≤ 1 * (r.den : ℚ) := mul_le_mul_of_nonneg_right hr.1.1.2 hden_pos.le
            _ = r.den := one_mul _
        exact_mod_cast hle
      have hcop : Nat.Coprime r.num.toNat r.den := by
        have hnat : r.num.toNat = r.num.natAbs := by
          rw [← Int.ofNat_inj]
          rw [Int.toNat_of_nonneg hnum_pos.le, Int.natAbs_of_nonneg hnum_pos.le]
        rw [hnat]; exact r.reduced
      have hnum1 : 1 ≤ r.num.toNat := by
        have h1 : (0 : ℕ) < r.num.toNat := Int.lt_toNat.mpr (by exact_mod_cast hnum_pos)
        omega
      exact ⟨⟨r.den, r.num.toNat⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨r.pos, hr.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnum1, hnum_le⟩, hcop⟩⟩), heq⟩
    · simp only [Rat.cast_div, Rat.cast_natCast]
  rw [hsum1, hsum2]
  dsimp only [S]
  rw [Finset.sum_sigma]
  have hsum_mu : ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ (Finset.Icc 1 q).filter (fun a ↦ Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ))) =
      ∑ q ∈ Finset.Icc 1 N, (μ q : ℂ) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp_rw [← mul_div_assoc]
    exact sum_exp_two_pi_I_coprime_div_eq_moebius (Finset.mem_Icc.mp hq).1
  rw [hsum_mu, mertens_natCast, mertensNat_def]
  push_cast; rfl

private lemma norm_exp_two_pi_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ ≤ 2 * Real.pi * |a - b| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, Complex.ofReal_sub, mul_sub, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · ring
  rw [hfac, norm_mul]
  have hnorm_b : ‖Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (b : ℂ) = ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hnorm_b, one_mul]
  let g : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (a - b),
      HasDerivAt g (2 * Real.pi * Complex.I * g t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (s : ℂ))
        (2 * Real.pi * Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (2 * Real.pi * Complex.I)
    exact (h1.cexp).congr_deriv (by dsimp [g]; ring)
  have hcont : Continuous fun t : ℝ ↦ 2 * Real.pi * Complex.I * g t := by
    dsimp [g]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (a - b))
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIcc (0 : ℝ) (a - b), ‖2 * Real.pi * Complex.I * g t‖ ≤ 2 * Real.pi :=
    fun t _ ↦ by
      have h2pi : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity [Real.pi_pos])]
      rw [norm_mul, norm_mul, h2pi, Complex.norm_I, mul_one]
      have hgt : ‖g t‖ = 1 := by
        dsimp [g]
        rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hgt, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht ↦ hbd t (Set.uIoc_subset_uIcc ht))

/-- **Landau's (1924) discrete `L^1` lower bound**: for all `N ≥ 2`,
`|M(N)| ≤ 2π * ∑_{i=1}^{A_N} |r_i - i/A_N|`. -/
theorem abs_mertens_le_two_pi_mul_fareyL1Sum {N : ℕ} (hN : 2 ≤ N) :
    |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyL1Sum N := by
  have hN1 : 1 ≤ N := by omega
  let A : ℕ := Rat.fareyCard N
  have hA2 : 2 ≤ A := by
    dsimp [A]
    rw [← fareyCount_one_eq_fareyCard]
    exact hN.trans (Rat.le_fareyCount_one N)
  have hsum_unif : ∑ j ∈ Finset.Icc 1 A,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (A : ℂ)) = 0 := by
    have hAne1 : A ≠ 1 := by omega
    simp only [sum_Icc_exp_two_pi_I_div_eq (by omega : 1 ≤ A), hAne1, ↓reduceIte]
  have hM_diff : (mertens (N : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc 1 A,
        (Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (A : ℂ)))) := by
    rw [Finset.sum_sub_distrib, sum_exp_two_pi_I_fareyElem_eq_mertens hN1]
    have h0 : ∑ j ∈ Finset.Icc 1 A, Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (A : ℂ))) = 0 := by
      simpa only [← mul_div_assoc] using hsum_unif
    rw [h0, sub_zero]
  have hnorm_eq : |mertens (N : ℝ)| = ‖(mertens (N : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hM_diff]
  calc ‖∑ j ∈ Finset.Icc 1 A,
        (Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (A : ℂ))))‖
      ≤ ∑ j ∈ Finset.Icc 1 A,
          ‖Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (A : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 A, 2 * Real.pi * |fareyDelta N j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := norm_exp_two_pi_I_mul_sub_le (Rat.fareyElem N j : ℝ) ((j : ℝ) / (A : ℝ))
        simpa [fareyDelta] using h
    _ = 2 * Real.pi * fareyL1Sum N := (Finset.mul_sum _ _ _).symm

/-- **Mikolás (1949) exponential Fourier identity**: for every `N ≥ 1`,
`∫₀¹ D_N(x) e^{2π i x} dx = - M(N) / (2π i)`. -/
theorem integral_fareyDiscrepancy_mul_exp {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1,
        (Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      -((mertens (N : ℝ) : ℂ) / (2 * Real.pi * Complex.I)) := by
  let A : ℕ := Rat.fareyCard N
  let E : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hint : ∀ u v : ℝ, IntervalIntegrable
      (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x) volume u v := fun u v ↦ by
    have hm_c : Measurable (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_fareyDiscrepancy N)).mul
        (by dsimp [E]; fun_prop : Continuous E).measurable
    refine intervalIntegrable_complex_of_measurable_bound _ hm_c u v
      ((Rat.fareyCard N : ℝ) + (max |u| |v|) * (Rat.fareyCard N : ℝ)) fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hEn : ‖E x‖ = 1 := by
      dsimp [E]
      rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hEn, mul_one]
    have hx_abs : |x| ≤ max |u| |v| := by
      rcases Set.mem_uIcc.mp hx with ⟨hux, hxv⟩ | ⟨hvx, hxu⟩
      · exact abs_le.mpr ⟨by linarith [neg_le_abs u, le_max_left |u| |v|],
          by linarith [le_abs_self v, le_max_right |u| |v|]⟩
      · exact abs_le.mpr ⟨by linarith [neg_le_abs v, le_max_right |u| |v|],
          by linarith [le_abs_self u, le_max_left |u| |v|]⟩
    exact (abs_fareyDiscrepancy_le N x).trans (by gcongr)
  have hpart :
      ∫ x in (0 : ℝ)..1, (Rat.fareyDiscrepancy N x : ℂ) * E x =
        ∑ k ∈ Finset.range A,
          ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
            (Rat.fareyDiscrepancy N x : ℂ) * E x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x : ℝ ↦ (Rat.fareyDiscrepancy N x : ℂ) * E x)
      (a := fun k : ℕ ↦ (Rat.fareyElem N k : ℝ)) (n := A) fun k _ ↦ hint _ _
    dsimp only [A] at hsum
    simp only [Rat.fareyElem_zero, Rat.cast_zero, Rat.fareyElem_fareyCard hN, Rat.cast_one] at hsum
    exact hsum.symm
  have hpiece : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          (Rat.fareyDiscrepancy N x : ℂ) * E x =
        ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x := by
    intro k hk
    have hk_lt : k < A := Finset.mem_range.mp hk
    have hle : (Rat.fareyElem N k : ℝ) ≤ (Rat.fareyElem N (k + 1) : ℝ) :=
      Rat.cast_le.mpr ((Rat.strictMonoOn_fareyElem hN).monotoneOn hk_lt.le hk_lt (Nat.le_succ k))
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [fareyDiscrepancy_eq_on_Ioo hN hk_lt hx]
    push_cast; rfl
  let u : ℕ → ℂ := fun k ↦ (k : ℂ) - (A : ℂ) * (Rat.fareyElem N k : ℂ)
  have hu0 : u 0 = 0 := by simp [u, Rat.fareyElem_zero]
  have huA : u A = 0 := by
    dsimp only [u, A]
    rw [Rat.fareyElem_fareyCard hN, Rat.cast_one, mul_one, sub_self]
  have hpiece_eval : ∀ k ∈ Finset.range A,
      ∫ x in (Rat.fareyElem N k : ℝ)..(Rat.fareyElem N (k + 1) : ℝ),
          ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x =
        (((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
            u k * E (Rat.fareyElem N k : ℝ)) / c) +
          ((A : ℂ) / c ^ 2) * (E (Rat.fareyElem N (k + 1) : ℝ) - E (Rat.fareyElem N k : ℝ)) := by
    intro k _
    let G_k : ℝ → ℂ := fun x ↦
      ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x / c + (A : ℂ) * E x / c ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (Rat.fareyElem N k : ℝ) (Rat.fareyElem N (k + 1) : ℝ),
        HasDerivAt G_k (((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x) x := fun x _ ↦ by
      have hL : HasDerivAt (fun t : ℝ ↦ (k : ℂ) - (A : ℂ) * (t : ℂ)) (-(A : ℂ)) x := by
        simpa using (hasDerivAt_const x (k : ℂ)).fun_sub
          ((Complex.ofRealCLM.hasDerivAt).const_mul (A : ℂ))
      have hE : HasDerivAt E (c * E x) x := by
        have harg : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (Complex.ofRealCLM.hasDerivAt).const_mul c
        exact (harg.cexp).congr_deriv (by dsimp [E, c]; ring)
      have hG := ((hL.fun_mul hE).div_const c).fun_add ((hE.const_mul (A : ℂ)).div_const (c ^ 2))
      refine hG.congr_deriv ?_
      field_simp [hc_ne]
      ring
    have hcont : Continuous fun x : ℝ ↦ ((k : ℂ) - (A : ℂ) * (x : ℂ)) * E x := by
      dsimp [E]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [G_k, u]
    have hcast : ∀ q : ℚ, (((q : ℝ) : ℂ)) = (q : ℂ) := fun q ↦ by push_cast; rfl
    simp_rw [hcast]
    have hudiff : ((k : ℂ) - (A : ℂ) * (Rat.fareyElem N (k + 1) : ℂ)) =
        (((k + 1 : ℕ) : ℂ) - (A : ℂ) * (Rat.fareyElem N (k + 1) : ℂ)) - 1 := by
      push_cast; ring
    rw [hudiff]
    ring
  rw [hpart, Finset.sum_congr rfl fun k hk ↦ (hpiece k hk).trans (hpiece_eval k hk),
    Finset.sum_add_distrib]
  have hE0 : E (Rat.fareyElem N 0 : ℝ) = 1 := by simp [E, Rat.fareyElem_zero]
  have hEA : E (Rat.fareyElem N A : ℝ) = 1 := by
    dsimp only [E, A]
    simp [Rat.fareyElem_fareyCard hN, Complex.exp_two_pi_mul_I]
  have htelE : ∑ k ∈ Finset.range A,
      (A : ℂ) / c ^ 2 * (E (Rat.fareyElem N (k + 1) : ℝ) - E (Rat.fareyElem N k : ℝ)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ ↦ E (Rat.fareyElem N k : ℝ)),
      hE0, hEA, sub_self, mul_zero]
  have htel1 : ∑ k ∈ Finset.range A,
      ((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
        u k * E (Rat.fareyElem N k : ℝ)) / c =
      -((mertens (N : ℝ) : ℂ) / c) := by
    rw [← Finset.sum_div]
    have hsplit : ∑ k ∈ Finset.range A,
        ((u (k + 1) - 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
          u k * E (Rat.fareyElem N k : ℝ)) =
        ∑ k ∈ Finset.range A,
          (u (k + 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
            u k * E (Rat.fareyElem N k : ℝ)) -
        ∑ k ∈ Finset.range A, E (Rat.fareyElem N (k + 1) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htelu : ∑ k ∈ Finset.range A,
        (u (k + 1) * E (Rat.fareyElem N (k + 1) : ℝ) -
          u k * E (Rat.fareyElem N k : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun k : ℕ ↦ u k * E (Rat.fareyElem N k : ℝ)), hu0, huA]
      ring
    have hsumE : ∑ k ∈ Finset.range A, E (Rat.fareyElem N (k + 1) : ℝ) = (mertens (N : ℝ) : ℂ) := by
      rw [← sum_exp_two_pi_I_fareyElem_eq_mertens hN]
      refine (sum_Icc_one_eq_sum_range A fun j ↦
        Complex.exp (2 * Real.pi * Complex.I * (Rat.fareyElem N j : ℂ))).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [E]
    rw [hsplit, htelu, zero_sub, hsumE, neg_div]
  rw [htel1, htelE, add_zero]

/-- **Mikolás (1949) continuous `L^1` lower bound**: for all `N ≥ 1`,
`|M(N)| ≤ 2π * ∫₀¹ |D_N(x)| dx`. -/
theorem abs_mertens_le_two_pi_mul_fareyContL1 {N : ℕ} (hN : 1 ≤ N) :
    |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyContL1 N := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hid := congrArg norm (integral_fareyDiscrepancy_mul_exp hN)
  have hrhs : ‖-((mertens (N : ℝ) : ℂ) / (2 * Real.pi * Complex.I))‖ =
      |mertens (N : ℝ)| / (2 * Real.pi) := by
    rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one]
  rw [hrhs] at hid
  have hint_bd :
      ‖∫ x in (0 : ℝ)..1,
          (Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ ≤
        ∫ x in (0 : ℝ)..1,
          ‖(Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hnorm_integrand : ∀ x : ℝ,
      ‖(Rat.fareyDiscrepancy N x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ =
        |Rat.fareyDiscrepancy N x| := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm_integrand] at hint_bd
  change ‖∫ x in (0 : ℝ)..1, _‖ ≤ fareyContL1 N at hint_bd
  rw [hid] at hint_bd
  exact (div_le_iff₀ hpi).mp hint_bd |>.trans_eq (by ring)

/-! ### 5. Forward RH Bounds, Cauchy–Schwarz, and Four Farey Equivalences -/

private lemma fareyL1Sum_sq_le (N : ℕ) :
    (fareyL1Sum N) ^ 2 ≤ (Rat.fareyCard N : ℝ) * fareyL2Sum N := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (Rat.fareyCard N))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |fareyDelta N i|)
  simpa [fareyL1Sum, fareyL2Sum, Nat.card_Icc] using hcs

private lemma fareyContL1_sq_le (N : ℕ) :
    (fareyContL1 N) ^ 2 ≤ fareyContL2 N := by
  have hi_abs : IntervalIntegrable (fun x : ℝ ↦ |Rat.fareyDiscrepancy N x|) volume 0 1 :=
    intervalIntegrable_fareyDiscrepancy_abs N 0 1
  have hi_sq : IntervalIntegrable (fun x : ℝ ↦ (Rat.fareyDiscrepancy N x) ^ 2) volume 0 1 :=
    intervalIntegrable_fareyDiscrepancy_sq N 0 1
  let t : ℝ := fareyContL1 N
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (t - |Rat.fareyDiscrepancy N x|) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : ∀ x : ℝ, (t - |Rat.fareyDiscrepancy N x|) ^ 2 =
      t ^ 2 - 2 * t * |Rat.fareyDiscrepancy N x| + (Rat.fareyDiscrepancy N x) ^ 2 := fun x ↦ by
    rw [sub_sq, sq_abs]
  simp_rw [hexp] at hnonneg
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ t ^ 2) volume 0 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 2 * t * |Rat.fareyDiscrepancy N x|) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bound _
      (measurable_const.mul (continuous_abs.measurable.comp (measurable_fareyDiscrepancy N))) 0 1
      (|2 * t| * ((Rat.fareyCard N : ℝ) + (Rat.fareyCard N : ℝ))) fun x hx ↦ ?_
    change abs (2 * t * abs (Rat.fareyDiscrepancy N x)) ≤ _
    rw [abs_mul, abs_abs]
    have hx_abs : |x| ≤ 1 := by
      rcases Set.mem_uIcc.mp hx with ⟨h0x, hx1⟩ | ⟨h1x, hx0⟩
      · exact abs_le.mpr ⟨by linarith, hx1⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbd : |Rat.fareyDiscrepancy N x| ≤ (Rat.fareyCard N : ℝ) + (Rat.fareyCard N : ℝ) :=
      (abs_fareyDiscrepancy_le N x).trans (by
        nlinarith [hx_abs, Nat.cast_nonneg (α := ℝ) (Rat.fareyCard N)])
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi_sq,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hnonneg
  change ((1 - 0 : ℝ) • (t ^ 2) - 2 * t * fareyContL1 N) + fareyContL2 N ≥ 0 at hnonneg
  dsimp [t] at hnonneg
  linarith

private lemma sum_Icc_rpow_neg_one_add_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, (u : ℝ) ^ (-(1 + α)) ≤ 1 + 1 / α := by
  cases M with
  | zero => simp; positivity
  | succ m =>
    have hIcc_ins : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_ins, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hstep : ∀ u ∈ Finset.Icc 2 (m + 1),
        (u : ℝ) ^ (-(1 + α)) ≤
          (1 / α) * (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) := by
      intro u hu
      have hu2 : 2 ≤ u := (Finset.mem_Icc.mp hu).1
      have hpred1 : 1 ≤ u - 1 := by omega
      have hpred_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast hpred1
      have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
      have hlt : ((u - 1 : ℕ) : ℝ) < (u : ℝ) := by
        have : u - 1 < u := by omega
        exact_mod_cast this
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc ((u - 1 : ℕ) : ℝ) (u : ℝ)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (-α)
          (Or.inl (hpred_pos.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((u - 1 : ℕ) : ℝ) (u : ℝ),
          HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * t ^ (-α - 1)) t := fun t ht ↦
        Real.hasDerivAt_rpow_const (Or.inl (hpred_pos.trans ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α)) _ hlt hcont hderiv
      have hsub1 : (u : ℝ) - ((u - 1 : ℕ) : ℝ) = 1 := by
        have : u = (u - 1) + 1 := by omega
        calc (u : ℝ) - ((u - 1 : ℕ) : ℝ) = (((u - 1) + 1 : ℕ) : ℝ) - ((u - 1 : ℕ) : ℝ) := by
              rw [← this]
          _ = 1 := by push_cast; ring
      rw [hsub1, div_one] at hslope
      have hdiff : ((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α) = α * c ^ (-α - 1) := by linarith
      have hc_pos : 0 < c := hpred_pos.trans hc.1
      have hle_c : (u : ℝ) ^ (-(1 + α)) ≤ c ^ (-α - 1) := by
        rw [show -(1 + α) = -α - 1 by ring]
        exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      calc (u : ℝ) ^ (-(1 + α)) ≤ (1 / α) * (α * (u : ℝ) ^ (-(1 + α))) := by
            field_simp [hα.ne']; exact le_rfl
        _ ≤ (1 / α) * (α * c ^ (-α - 1)) := by gcongr
        _ = (1 / α) * (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) := by rw [← hdiff]
    have htel : ∑ u ∈ Finset.Icc 2 (m + 1), (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) ≤ 1 := by
      let g : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-α)
      have heq : ∑ u ∈ Finset.Icc 2 (m + 1), (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) =
          ∑ k ∈ Finset.range m, (g k - g (k + 1)) := by
        rw [sum_Icc_two_eq_sum_range m fun u ↦ ((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [g]
        rw [show k + 2 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega]
      rw [heq, Finset.sum_range_sub' g m]
      dsimp only [g]
      rw [show (0 + 1 : ℕ) = 1 by rfl, Nat.cast_one, Real.one_rpow]
      have hm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg (by positivity) _
      linarith
    calc 1 + ∑ u ∈ Finset.Icc 2 (m + 1), (u : ℝ) ^ (-(1 + α))
        ≤ 1 + ∑ u ∈ Finset.Icc 2 (m + 1),
            (1 / α) * (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) := by
          gcongr with u hu; exact hstep u hu
      _ = 1 + (1 / α) * ∑ u ∈ Finset.Icc 2 (m + 1),
            (((u - 1 : ℕ) : ℝ) ^ (-α) - (u : ℝ) ^ (-α)) := by
          rw [← Finset.mul_sum]
      _ ≤ 1 + (1 / α) * 1 := by gcongr
      _ = 1 + 1 / α := by ring

/-- **Franel's forward `L^2` Farey bound under RH**: assuming `RiemannHypothesis`, for every
`ε > 0`, `fareyL2Sum N = O(N ^ (-1 + ε))` as `N → ∞`. -/
theorem fareyL2Sum_isBigO_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    fareyL2Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 + ε) := by
  let η : ℝ := min (ε / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  obtain ⟨C, hC_pos, hM⟩ :=
    (_root_.ArithmeticFunction.riemannHypothesis_iff_norm_mertens_le.mp hRH) η hη0
  have hM_nat : ∀ n : ℕ, |mertens (n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + η) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.cast_zero, mertens_zero, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    · exact hM n (by exact_mod_cast Nat.pos_of_ne_zero hn0)
  let K : ℝ := 3 * C ^ 2 * (1 + 1 / (2 * η))
  have hK_nn : 0 ≤ K := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hdouble :
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
          ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) ≤
      9 * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η) := by
    let T := (Finset.Icc 1 N).sigma fun g ↦ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g)
    let f : ℕ → ℕ → ℕ → ℝ := fun g u v ↦
      |mertens ((N / (g * u) : ℕ) : ℝ)| * |mertens ((N / (g * v) : ℕ) : ℝ)| /
        ((u : ℝ) * (v : ℝ))
    have hle_abs : ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          mertens ((N / a : ℕ) : ℝ) * mertens ((N / b : ℕ) : ℝ) *
            ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * (b : ℝ))) ≤
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
            ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) := by
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hgcd_nn : 0 ≤ (Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ)) := by positivity
      calc mertens ((N / p.1 : ℕ) : ℝ) * mertens ((N / p.2 : ℕ) : ℝ) *
            ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ)))
          ≤ |mertens ((N / p.1 : ℕ) : ℝ) * mertens ((N / p.2 : ℕ) : ℝ)| *
              ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hgcd_nn
        _ = |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
              ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) := by rw [abs_mul]
    have hmap_sub : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
            ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        ∑ q ∈ T, f q.1 q.2.1 q.2.2 := by
      let mapfn : ℕ × ℕ → Σ g : ℕ, ℕ × ℕ := fun p ↦
        ⟨Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)⟩
      have hinj : ∀ p₁ ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ∀ p₂ ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          mapfn p₁ = mapfn p₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hu := congrArg (fun z : Σ g : ℕ, ℕ × ℕ ↦ z.1 * z.2.1) heq
        have hv := congrArg (fun z : Σ g : ℕ, ℕ × ℕ ↦ z.1 * z.2.2) heq
        dsimp [mapfn] at hu hv
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2),
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)] at hu
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)] at hv
        exact Prod.ext hu hv
      have himg_sub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image mapfn ⊆ T := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        simp only [Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1
        have hg_le : Nat.gcd p.1 p.2 ≤ N :=
          (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)).trans hp.1.2
        have hu_pos : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hu_le : p.1 / Nat.gcd p.1 p.2 ≤ N / Nat.gcd p.1 p.2 :=
          Nat.div_le_div_right hp.1.2
        have hv_pos : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd hp.2.1 (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        have hv_le : p.2 / Nat.gcd p.1 p.2 ≤ N / Nat.gcd p.1 p.2 :=
          Nat.div_le_div_right hp.2.2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
            Finset.mem_Icc.mpr ⟨hv_pos, hv_le⟩⟩⟩
      have hterm_eq : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
            ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) =
          f (mapfn p).1 (mapfn p).2.1 (mapfn p).2.2 := fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc] at hp
        let g := Nat.gcd p.1 p.2
        have hg_pos : (0 : ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left p.2 hp.1.1
        have hp1_eq : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
        have hp2_eq : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
        have hp1R : (p.1 : ℝ) = (g : ℝ) * ((p.1 / g : ℕ) : ℝ) := by exact_mod_cast hp1_eq.symm
        have hp2R : (p.2 : ℝ) = (g : ℝ) * ((p.2 / g : ℕ) : ℝ) := by exact_mod_cast hp2_eq.symm
        dsimp only [mapfn, f]
        change |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
            ((g : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ))) =
          |mertens ((N / (g * (p.1 / g)) : ℕ) : ℝ)| * |mertens ((N / (g * (p.2 / g)) : ℕ) : ℝ)| /
            (((p.1 / g : ℕ) : ℝ) * ((p.2 / g : ℕ) : ℝ))
        rw [hp1_eq, hp2_eq, hp1R, hp2R]
        field_simp [hg_pos.ne']
      let F : (Σ _ : ℕ, ℕ × ℕ) → ℝ := fun q ↦ f q.1 q.2.1 q.2.2
      calc ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            |mertens ((N / p.1 : ℕ) : ℝ)| * |mertens ((N / p.2 : ℕ) : ℝ)| *
              ((Nat.gcd p.1 p.2 : ℝ) ^ 2 / ((p.1 : ℝ) * (p.2 : ℝ)))
          = ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, F (mapfn p) :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image mapfn, F q :=
            (Finset.sum_image (fun x hx y hy hxy ↦
              hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy)).symm
        _ ≤ ∑ q ∈ T, F q :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun q _ _ ↦ by dsimp [F, f]; positivity
    have htriple_bd : ∑ q ∈ T, f q.1 q.2.1 q.2.2 ≤
        9 * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η) := by
      dsimp only [T, f]
      rw [Finset.sum_sigma]
      have hterm_bd : ∀ g ∈ Finset.Icc 1 N, ∀ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g),
          |mertens ((N / (g * uv.1) : ℕ) : ℝ)| * |mertens ((N / (g * uv.2) : ℕ) : ℝ)| /
            ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤
          C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η)) *
            ((uv.1 : ℝ) ^ (-(3 / 2 : ℝ)) * (uv.2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
        intro g hg uv huv
        have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
        have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg1
        have hu1 : 1 ≤ uv.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp huv).1).1
        have hv1 : 1 ≤ uv.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp huv).2).1
        have hu_pos : (0 : ℝ) < uv.1 := by exact_mod_cast hu1
        have hv_pos : (0 : ℝ) < uv.2 := by exact_mod_cast hv1
        have hM_u : |mertens ((N / (g * uv.1) : ℕ) : ℝ)| ≤
            C * (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.1 : ℝ) ^ (-(1 / 2 + η)) := by
          have h1 := hM_nat (N / (g * uv.1))
          have hdiv : ((N / (g * uv.1) : ℕ) : ℝ) ≤ (N : ℝ) / ((g : ℝ) * (uv.1 : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hg_pos hu_pos)]
            exact_mod_cast Nat.div_mul_le_self N (g * uv.1)
          have hr : ((N / (g * uv.1) : ℕ) : ℝ) ^ (1 / 2 + η) ≤
              ((N : ℝ) / ((g : ℝ) * (uv.1 : ℝ))) ^ (1 / 2 + η) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by linarith)
          have hpow : ((N : ℝ) / ((g : ℝ) * (uv.1 : ℝ))) ^ (1 / 2 + η) =
              (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.1 : ℝ) ^ (-(1 / 2 + η)) := by
            rw [Real.div_rpow hN_pos.le (mul_nonneg hg_pos.le hu_pos.le),
              Real.mul_rpow hg_pos.le hu_pos.le, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg hg_pos.le, ← Real.rpow_neg hu_pos.le, mul_assoc]
          rw [hpow] at hr
          calc |mertens ((N / (g * uv.1) : ℕ) : ℝ)| ≤ C * ((N / (g * uv.1) : ℕ) : ℝ) ^ (1 / 2 + η) := h1
            _ ≤ C * ((N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) *
                  (uv.1 : ℝ) ^ (-(1 / 2 + η))) := mul_le_mul_of_nonneg_left hr hC_pos.le
            _ = _ := by ring
        have hM_v : |mertens ((N / (g * uv.2) : ℕ) : ℝ)| ≤
            C * (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.2 : ℝ) ^ (-(1 / 2 + η)) := by
          have h1 := hM_nat (N / (g * uv.2))
          have hdiv : ((N / (g * uv.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((g : ℝ) * (uv.2 : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hg_pos hv_pos)]
            exact_mod_cast Nat.div_mul_le_self N (g * uv.2)
          have hr : ((N / (g * uv.2) : ℕ) : ℝ) ^ (1 / 2 + η) ≤
              ((N : ℝ) / ((g : ℝ) * (uv.2 : ℝ))) ^ (1 / 2 + η) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by linarith)
          have hpow : ((N : ℝ) / ((g : ℝ) * (uv.2 : ℝ))) ^ (1 / 2 + η) =
              (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.2 : ℝ) ^ (-(1 / 2 + η)) := by
            rw [Real.div_rpow hN_pos.le (mul_nonneg hg_pos.le hv_pos.le),
              Real.mul_rpow hg_pos.le hv_pos.le, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg hg_pos.le, ← Real.rpow_neg hv_pos.le, mul_assoc]
          rw [hpow] at hr
          calc |mertens ((N / (g * uv.2) : ℕ) : ℝ)| ≤ C * ((N / (g * uv.2) : ℕ) : ℝ) ^ (1 / 2 + η) := h1
            _ ≤ C * ((N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) *
                  (uv.2 : ℝ) ^ (-(1 / 2 + η))) := mul_le_mul_of_nonneg_left hr hC_pos.le
            _ = _ := by ring
        have hu_exp : (uv.1 : ℝ) ^ (-(1 / 2 + η)) / (uv.1 : ℝ) ≤ (uv.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have heq : (uv.1 : ℝ) ^ (-(1 / 2 + η)) / (uv.1 : ℝ) = (uv.1 : ℝ) ^ (-(3 / 2 : ℝ) - η) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
          rw [heq]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu1) (by linarith)
        have hv_exp : (uv.2 : ℝ) ^ (-(1 / 2 + η)) / (uv.2 : ℝ) ≤ (uv.2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have heq : (uv.2 : ℝ) ^ (-(1 / 2 + η)) / (uv.2 : ℝ) = (uv.2 : ℝ) ^ (-(3 / 2 : ℝ) - η) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hv_pos]; congr 1; ring
          rw [heq]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv1) (by linarith)
        have hN_pow : (N : ℝ) ^ (1 / 2 + η) * (N : ℝ) ^ (1 / 2 + η) = (N : ℝ) ^ (1 + 2 * η) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        have hg_pow : (g : ℝ) ^ (-(1 / 2 + η)) * (g : ℝ) ^ (-(1 / 2 + η)) = (g : ℝ) ^ (-(1 + 2 * η)) := by
          rw [← Real.rpow_add hg_pos]; congr 1; ring
        calc |mertens ((N / (g * uv.1) : ℕ) : ℝ)| * |mertens ((N / (g * uv.2) : ℕ) : ℝ)| /
              ((uv.1 : ℝ) * (uv.2 : ℝ))
            ≤ (C * (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.1 : ℝ) ^ (-(1 / 2 + η))) *
                (C * (N : ℝ) ^ (1 / 2 + η) * (g : ℝ) ^ (-(1 / 2 + η)) * (uv.2 : ℝ) ^ (-(1 / 2 + η))) /
                ((uv.1 : ℝ) * (uv.2 : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul hM_u hM_v (abs_nonneg _) (by positivity))
                (by positivity)
          _ = C ^ 2 * ((N : ℝ) ^ (1 / 2 + η) * (N : ℝ) ^ (1 / 2 + η)) *
                ((g : ℝ) ^ (-(1 / 2 + η)) * (g : ℝ) ^ (-(1 / 2 + η))) *
                (((uv.1 : ℝ) ^ (-(1 / 2 + η)) / (uv.1 : ℝ)) *
                  ((uv.2 : ℝ) ^ (-(1 / 2 + η)) / (uv.2 : ℝ))) := by ring
          _ ≤ C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η)) *
                ((uv.1 : ℝ) ^ (-(3 / 2 : ℝ)) * (uv.2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
              rw [hN_pow, hg_pow]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hu_exp hv_exp (by positivity) (by positivity))
                (by positivity)
      have hinner : ∀ g ∈ Finset.Icc 1 N,
          ∑ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g),
            |mertens ((N / (g * uv.1) : ℕ) : ℝ)| * |mertens ((N / (g * uv.2) : ℕ) : ℝ)| /
              ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤
          9 * C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η)) := fun g hg ↦ by
        have h1 : ∑ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g),
              (C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η)) *
                ((uv.1 : ℝ) ^ (-(3 / 2 : ℝ)) * (uv.2 : ℝ) ^ (-(3 / 2 : ℝ)))) =
            (C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η))) *
              (∑ u ∈ Finset.Icc 1 (N / g), (u : ℝ) ^ (-(3 / 2 : ℝ))) *
              (∑ v ∈ Finset.Icc 1 (N / g), (v : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]; ring
        have hu_sum : ∑ u ∈ Finset.Icc 1 (N / g), (u : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
          have h := sum_Icc_rpow_neg_one_add_le (by norm_num : (0 : ℝ) < 1 / 2) (N / g)
          norm_num at h ⊢; exact h
        calc ∑ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g), _
            ≤ ∑ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g), _ :=
              Finset.sum_le_sum (hterm_bd g hg)
          _ = _ := h1
          _ ≤ (C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η))) * 3 * 3 := by
              gcongr
          _ = 9 * C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η)) := by ring
      have hg_sum : ∑ g ∈ Finset.Icc 1 N, (g : ℝ) ^ (-(1 + 2 * η)) ≤ 1 + 1 / (2 * η) :=
        sum_Icc_rpow_neg_one_add_le (by linarith) N
      calc ∑ g ∈ Finset.Icc 1 N, ∑ uv ∈ Finset.Icc 1 (N / g) ×ˢ Finset.Icc 1 (N / g), _
          ≤ ∑ g ∈ Finset.Icc 1 N, (9 * C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (g : ℝ) ^ (-(1 + 2 * η))) :=
            Finset.sum_le_sum hinner
        _ = 9 * C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * ∑ g ∈ Finset.Icc 1 N, (g : ℝ) ^ (-(1 + 2 * η)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 9 * C ^ 2 * (N : ℝ) ^ (1 + 2 * η) * (1 + 1 / (2 * η)) := by gcongr
        _ = 9 * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η) := by ring
    exact (hle_abs.trans hmap_sub).trans htriple_bd
  have hAL2 : (Rat.fareyCard N : ℝ) * fareyL2Sum N ≤
      (3 / 4 : ℝ) * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η) := by
    rw [franel_identity hN1]
    have : ((1 / 12 : ℝ) * (9 * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η))) =
        (3 / 4 : ℝ) * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η) := by ring
    linarith [hdouble]
  have hL2_bd : fareyL2Sum N ≤ K * (N : ℝ) ^ (-1 + 2 * η) := by
    have hcard := Rat.quarter_mul_sq_le_fareyCard N
    have hL2_nn : 0 ≤ fareyL2Sum N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul : (1 / 4 : ℝ) * (N : ℝ) ^ 2 * fareyL2Sum N ≤ (Rat.fareyCard N : ℝ) * fareyL2Sum N :=
      mul_le_mul_of_nonneg_right hcard hL2_nn
    have hdiv : fareyL2Sum N ≤
        4 * ((3 / 4 : ℝ) * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η)) / (N : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hN_pos)]
      linarith [hmul.trans hAL2]
    have hpow : (N : ℝ) ^ (1 + 2 * η) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-1 + 2 * η) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    calc fareyL2Sum N ≤ 4 * ((3 / 4 : ℝ) * C ^ 2 * (1 + 1 / (2 * η)) * (N : ℝ) ^ (1 + 2 * η)) /
            (N : ℝ) ^ 2 := hdiv
      _ = K * ((N : ℝ) ^ (1 + 2 * η) / (N : ℝ) ^ 2) := by dsimp [K]; ring
      _ = K * (N : ℝ) ^ (-1 + 2 * η) := by rw [hpow]
  have hmono : (N : ℝ) ^ (-1 + 2 * η) ≤ (N : ℝ) ^ (-1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hL2_nn : 0 ≤ fareyL2Sum N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL2_nn,
    abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact hL2_bd.trans (mul_le_mul_of_nonneg_left hmono hK_nn)

/-- **Forward `L^1` Farey bound under RH**: assuming `RiemannHypothesis`, for every `ε > 0`,
`fareyL1Sum N = O(N ^ (1 / 2 + ε))` as `N → ∞`. -/
theorem fareyL1Sum_isBigO_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    fareyL1Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (fareyL2Sum_isBigO_of_rh hRH (by linarith : 0 < 2 * ε))
  let C : ℝ := Real.sqrt (max K 0)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL2_bd : fareyL2Sum N ≤ max K 0 * (N : ℝ) ^ (-1 + 2 * ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsq : (fareyL1Sum N) ^ 2 ≤ (C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    have hcard : (Rat.fareyCard N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Rat.fareyCard_le_sq N
    have hC2 : C ^ 2 = max K 0 := Real.sq_sqrt (le_max_right _ _)
    have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε) = ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2,
        ← Real.rpow_add hN_pos, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    calc (fareyL1Sum N) ^ 2 ≤ (Rat.fareyCard N : ℝ) * fareyL2Sum N := fareyL1Sum_sq_le N
      _ ≤ (N : ℝ) ^ 2 * (max K 0 * (N : ℝ) ^ (-1 + 2 * ε)) :=
          mul_le_mul hcard hL2_bd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = max K 0 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε)) := by ring
      _ = C ^ 2 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by rw [hC2, hpow]
      _ = (C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by ring
  have hL1_nn : 0 ≤ fareyL1Sum N := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL1_nn,
    abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc fareyL1Sum N = Real.sqrt ((fareyL1Sum N) ^ 2) := (Real.sqrt_sq hL1_nn).symm
    _ ≤ Real.sqrt ((C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C * (N : ℝ) ^ (1 / 2 + ε) :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))

/-- **Forward continuous `L^2` Farey bound under RH (Mikolás 1949)**: assuming
`RiemannHypothesis`, for every `ε > 0`, `fareyContL2 N = O(N ^ (1 + ε))` as `N → ∞`. -/
theorem fareyContL2_isBigO_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    fareyContL2 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (fareyL2Sum_isBigO_of_rh hRH hε)
  refine Asymptotics.isBigO_iff.mpr ⟨max K 0 + 1 / 3, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL2_bd : fareyL2Sum N ≤ max K 0 * (N : ℝ) ^ (-1 + ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hcL2_nn : 0 ≤ fareyContL2 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hcard : (Rat.fareyCard N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Rat.fareyCard_le_sq N
  have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + ε) = (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  have h1_le : 1 ≤ (N : ℝ) ^ (1 + ε) := Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcL2_nn,
    abs_of_nonneg (Real.rpow_nonneg hN_pos.le _), fareyContL2_eq_fareyCard_mul_fareyL2Sum_add hN1]
  calc (Rat.fareyCard N : ℝ) * fareyL2Sum N + 1 / 3
      ≤ (N : ℝ) ^ 2 * (max K 0 * (N : ℝ) ^ (-1 + ε)) + 1 / 3 := by
        gcongr
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = max K 0 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + ε)) + 1 / 3 := by ring
    _ = max K 0 * (N : ℝ) ^ (1 + ε) + 1 / 3 := by rw [hpow]
    _ ≤ max K 0 * (N : ℝ) ^ (1 + ε) + (1 / 3) * (N : ℝ) ^ (1 + ε) := by linarith
    _ = (max K 0 + 1 / 3) * (N : ℝ) ^ (1 + ε) := by ring

/-- **Forward continuous `L^1` Farey bound under RH (Mikolás 1949)**: assuming
`RiemannHypothesis`, for every `ε > 0`, `fareyContL1 N = O(N ^ (1 / 2 + ε))` as `N → ∞`. -/
theorem fareyContL1_isBigO_of_rh (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    fareyContL1 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (fareyContL2_isBigO_of_rh hRH (by linarith : 0 < 2 * ε))
  let C : ℝ := Real.sqrt (max K 0)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcL2_nn : 0 ≤ fareyContL2 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hcL2_bd : fareyContL2 N ≤ max K 0 * (N : ℝ) ^ (1 + 2 * ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcL2_nn,
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : (N : ℝ) ^ (1 + 2 * ε) = ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hN_pos.le]
    congr 1; push_cast; ring
  have hsq : (fareyContL1 N) ^ 2 ≤ (C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    calc (fareyContL1 N) ^ 2 ≤ fareyContL2 N := fareyContL1_sq_le N
      _ ≤ max K 0 * (N : ℝ) ^ (1 + 2 * ε) := hcL2_bd
      _ = C ^ 2 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by rw [Real.sq_sqrt (le_max_right _ _), hpow]
      _ = (C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by ring
  have hcL1_nn : 0 ≤ fareyContL1 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcL1_nn,
    abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc fareyContL1 N = Real.sqrt ((fareyContL1 N) ^ 2) := (Real.sqrt_sq hcL1_nn).symm
    _ ≤ Real.sqrt ((C * (N : ℝ) ^ (1 / 2 + ε)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C * (N : ℝ) ^ (1 / 2 + ε) :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))

private lemma riemannHypothesis_of_mertensNat_isBigO
    (h : ∀ ε : ℝ, 0 < ε → (fun N : ℕ ↦ |mertens (N : ℝ)|) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine _root_.ArithmeticFunction.riemannHypothesis_of_forall_pos_mertens_isBigO fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (h ε hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  let X₀ : ℝ := max (N₀ : ℝ) 1
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx
  let N : ℕ := ⌊x⌋₊
  have hN0 : N₀ ≤ N := Nat.le_floor ((le_max_left (N₀ : ℝ) 1).trans hx)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hM_eq : mertens x = mertens (N : ℝ) := by
    rw [mertens_eq_cast_mertensNat x, mertens_natCast]
  have hbd := hN₀ N hN0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), hM_eq]
  calc |mertens (N : ℝ)| ≤ C * (N : ℝ) ^ (1 / 2 + ε) := hbd
    _ ≤ max C 0 * (N : ℝ) ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * x ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hNx (by positivity)) (le_max_right _ _)

/-- **Franel (1924) discrete `L^2` equivalence**:
`RiemannHypothesis ↔ ∀ ε > 0, fareyL2Sum =O[atTop] (fun N ↦ (N : ℝ) ^ (-1 + ε))`. -/
theorem riemannHypothesis_iff_fareyL2Sum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → fareyL2Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-1 + ε) := by
  refine ⟨fun hRH _ hε ↦ fareyL2Sum_isBigO_of_rh hRH hε, fun h ↦ ?_⟩
  refine riemannHypothesis_of_mertensNat_isBigO fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (h (2 * ε) (by linarith))
  let C : ℝ := 2 * Real.pi * Real.sqrt (max K 0)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 2] with N hN hN2
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL2_bd : fareyL2Sum N ≤ max K 0 * (N : ℝ) ^ (-1 + 2 * ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hL1_sq : (fareyL1Sum N) ^ 2 ≤ (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    have hcard : (Rat.fareyCard N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Rat.fareyCard_le_sq N
    have hpow : (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε) = ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2,
        ← Real.rpow_add hN_pos, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    calc (fareyL1Sum N) ^ 2 ≤ (Rat.fareyCard N : ℝ) * fareyL2Sum N := fareyL1Sum_sq_le N
      _ ≤ (N : ℝ) ^ 2 * (max K 0 * (N : ℝ) ^ (-1 + 2 * ε)) :=
          mul_le_mul hcard hL2_bd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = max K 0 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε)) := by ring
      _ = Real.sqrt (max K 0) ^ 2 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
          rw [Real.sq_sqrt (le_max_right _ _), hpow]
      _ = (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by ring
  have hL1_nn : 0 ≤ fareyL1Sum N := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hL1_bd : fareyL1Sum N ≤ Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε) :=
    calc fareyL1Sum N = Real.sqrt ((fareyL1Sum N) ^ 2) := (Real.sqrt_sq hL1_nn).symm
      _ ≤ Real.sqrt ((Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2) :=
          Real.sqrt_le_sqrt hL1_sq
      _ = Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε) :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyL1Sum N := abs_mertens_le_two_pi_mul_fareyL1Sum hN2
    _ ≤ 2 * Real.pi * (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hL1_bd (by positivity [Real.pi_pos])
    _ = C * (N : ℝ) ^ (1 / 2 + ε) := by dsimp [C]; ring

/-- **Landau (1924) discrete `L^1` equivalence**:
`RiemannHypothesis ↔ ∀ ε > 0, fareyL1Sum =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 2 + ε))`. -/
theorem riemannHypothesis_iff_fareyL1Sum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → fareyL1Sum =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) := by
  refine ⟨fun hRH _ hε ↦ fareyL1Sum_isBigO_of_rh hRH hε, fun h ↦ ?_⟩
  refine riemannHypothesis_of_mertensNat_isBigO fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (h ε hε)
  refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.pi * max K 0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 2] with N hN hN2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1_bd : fareyL1Sum N ≤ max K 0 * (N : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyL1Sum N := abs_mertens_le_two_pi_mul_fareyL1Sum hN2
    _ ≤ 2 * Real.pi * (max K 0 * (N : ℝ) ^ (1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hL1_bd (by positivity [Real.pi_pos])
    _ = 2 * Real.pi * max K 0 * (N : ℝ) ^ (1 / 2 + ε) := by ring

/-- **Mikolás (1949) continuous `L^2` equivalence**:
`RiemannHypothesis ↔ ∀ ε > 0, fareyContL2 =O[atTop] (fun N ↦ (N : ℝ) ^ (1 + ε))`. -/
theorem riemannHypothesis_iff_fareyContL2_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → fareyContL2 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε) := by
  refine ⟨fun hRH _ hε ↦ fareyContL2_isBigO_of_rh hRH hε, fun h ↦ ?_⟩
  refine riemannHypothesis_of_mertensNat_isBigO fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (h (2 * ε) (by linarith))
  let C : ℝ := 2 * Real.pi * Real.sqrt (max K 0)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcL2_nn : 0 ≤ fareyContL2 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hcL2_bd : fareyContL2 N ≤ max K 0 * (N : ℝ) ^ (1 + 2 * ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcL2_nn,
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hcL1_sq : (fareyContL1 N) ^ 2 ≤ (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    have hpow : (N : ℝ) ^ (1 + 2 * ε) = ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hN_pos.le]
      congr 1; push_cast; ring
    calc (fareyContL1 N) ^ 2 ≤ fareyContL2 N := fareyContL1_sq_le N
      _ ≤ max K 0 * (N : ℝ) ^ (1 + 2 * ε) := hcL2_bd
      _ = Real.sqrt (max K 0) ^ 2 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
          rw [Real.sq_sqrt (le_max_right _ _), hpow]
      _ = (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by ring
  have hcL1_nn : 0 ≤ fareyContL1 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hcL1_bd : fareyContL1 N ≤ Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε) :=
    calc fareyContL1 N = Real.sqrt ((fareyContL1 N) ^ 2) := (Real.sqrt_sq hcL1_nn).symm
      _ ≤ Real.sqrt ((Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) ^ 2) :=
          Real.sqrt_le_sqrt hcL1_sq
      _ = Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε) :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyContL1 N := abs_mertens_le_two_pi_mul_fareyContL1 hN1
    _ ≤ 2 * Real.pi * (Real.sqrt (max K 0) * (N : ℝ) ^ (1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hcL1_bd (by positivity [Real.pi_pos])
    _ = C * (N : ℝ) ^ (1 / 2 + ε) := by dsimp [C]; ring

/-- **Mikolás (1949) continuous `L^1` equivalence**:
`RiemannHypothesis ↔ ∀ ε > 0, fareyContL1 =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 2 + ε))`. -/
theorem riemannHypothesis_iff_fareyContL1_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → fareyContL1 =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 + ε) := by
  refine ⟨fun hRH _ hε ↦ fareyContL1_isBigO_of_rh hRH hε, fun h ↦ ?_⟩
  refine riemannHypothesis_of_mertensNat_isBigO fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp (h ε hε)
  refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.pi * max K 0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hN hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcL1_nn : 0 ≤ fareyContL1 N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hcL1_bd : fareyContL1 N ≤ max K 0 * (N : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcL1_nn,
      abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  calc |mertens (N : ℝ)| ≤ 2 * Real.pi * fareyContL1 N := abs_mertens_le_two_pi_mul_fareyContL1 hN1
    _ ≤ 2 * Real.pi * (max K 0 * (N : ℝ) ^ (1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hcL1_bd (by positivity [Real.pi_pos])
    _ = 2 * Real.pi * max K 0 * (N : ℝ) ^ (1 / 2 + ε) := by ring

end MathPapers.MertensFareyLi
