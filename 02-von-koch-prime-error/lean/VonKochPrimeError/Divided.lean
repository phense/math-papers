module

public import VonKochPrimeError.Curvature
import Mathlib.Analysis.Convex.Slope

/-!
# Divided differences of truncated quadratics

Take a second divided difference in reciprocal coordinates. The two
parts of the square, on the positive and negative half-lines, are
convex. Their divided differences are nonnegative and add up to the
coefficient of the full square. This controls every prime in the
transition interval, even if a node lies exactly at the prime.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def divided (l m r A B C : ℝ) : ℝ :=
  ((C-B)/(r-m) - (B-A)/(m-l))/(r-l)

def triple (f : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  divided (1/c) (1/b) (1/a) (f c) (f b) (f a)

lemma divided_add (l m r A B C D E F : ℝ) :
    divided l m r (A+D) (B+E) (C+F) = divided l m r A B C + divided l m r D E F := by
  unfold divided
  ring

lemma triple_sub (f g : ℝ → ℝ) (a b c : ℝ) :
    triple (fun t => f t - g t) a b c = triple f a b c - triple g a b c := by
  unfold triple divided
  ring

private lemma coefficient {l m r : ℝ} (hl : l < m) (hr : m < r) (p : ℝ) :
    divided l m r ((1-p*l)^2) ((1-p*m)^2) ((1-p*r)^2) = p^2 := by
  unfold divided
  have h₁ : 0 < m-l := sub_pos.mpr hl
  have h₂ : 0 < r-m := sub_pos.mpr hr
  have h₃ : 0 < r-l := sub_pos.mpr (hl.trans hr)
  field_simp
  ring

private lemma positive_square (d e : ℝ) :
    ConvexOn ℝ univ (fun u : ℝ => max 0 (d+e*u)^2) := by
  have he : ConvexOn ℝ univ (fun u : ℝ => d+e*u) := by
    refine ⟨convex_univ,fun x _ y _ a b _ _ h => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination -d*h
  exact ((convexOn_const 0 convex_univ).sup he).pow (fun _ _ => le_max_left ..) 2

private lemma dd_nonneg {l m r : ℝ} (hl : l < m) (hr : m < r)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    0 ≤ divided l m r (f l) (f m) (f r) :=
  div_nonneg (sub_nonneg.mpr (hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hl hr))
    (sub_nonneg.mpr (hl.trans hr).le)

private lemma split_square (p u : ℝ) :
    max 0 (1-p*u)^2 + max 0 (-1+p*u)^2 = (1-p*u)^2 := by
  rcases le_total (p*u) 1 with h|h
  · rw [max_eq_right (by linarith : 0 ≤ 1-p*u),max_eq_left (by linarith : -1+p*u ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 1-p*u ≤ 0),max_eq_right (by linarith : 0 ≤ -1+p*u)]
    ring

theorem divided_bounds {l m r : ℝ} (hl : l < m) (hr : m < r) (p : ℝ) :
    0 ≤ divided l m r (max 0 (1-p*l)^2) (max 0 (1-p*m)^2) (max 0 (1-p*r)^2) ∧
    divided l m r (max 0 (1-p*l)^2) (max 0 (1-p*m)^2) (max 0 (1-p*r)^2) ≤ p^2 := by
  have hf : ConvexOn ℝ univ (fun u : ℝ => max 0 (1-p*u)^2) := by
    simpa only [neg_mul,← sub_eq_add_neg] using positive_square 1 (-p)
  refine ⟨dd_nonneg hl hr hf,?_⟩
  have hh := dd_nonneg hl hr (positive_square (-1) p)
  refine (le_add_of_nonneg_right hh).trans_eq ?_
  rw [← divided_add,split_square,split_square,split_square,coefficient hl hr]

def kernel (p t : ℝ) : ℝ := max 0 (1-p/t)^2

variable {a b c : ℝ}

theorem triple_bounds (ha : 0 < a) (hab : a < b) (hbc : b < c) (p : ℝ) :
    0 ≤ triple (kernel p) a b c ∧ triple (kernel p) a b c ≤ p^2 := by
  have h₁ := one_div_lt_one_div_of_lt (ha.trans hab) hbc
  have h₂ := one_div_lt_one_div_of_lt ha hab
  simpa only [triple,kernel,mul_one_div] using divided_bounds h₁ h₂ p

theorem triple_exact (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {p : ℝ} (hp : p ≤ a) : triple (kernel p) a b c = p^2 := by
  have h₁ := one_div_lt_one_div_of_lt (ha.trans hab) hbc
  have h₂ := one_div_lt_one_div_of_lt ha hab
  have he (t : ℝ) (ht : a ≤ t) : kernel p t = (1-p*(1/t))^2 := by
    rw [kernel,mul_one_div,max_eq_right (sub_nonneg.mpr ((div_le_one (ha.trans_le ht)).mpr
      (hp.trans ht)))]
  rw [triple,he c (hab.trans hbc).le,he b hab.le,he a le_rfl,coefficient h₁ h₂]

/-- Covariance under simultaneous scaling of the sample locations. -/
theorem triple_scale (f : ℝ → ℝ) (a b c : ℝ) {q : ℝ} (hq : 0 < q) :
    triple (fun t => f (t/q)) a b c = q^2 * triple f (a/q) (b/q) (c/q) := by
  have he (x : ℝ) : 1/(x/q) = q*(1/x) := by rw [div_div_eq_mul_div,one_mul,mul_one_div]
  rw [triple,triple,he,he,he,divided,divided,← mul_sub,← mul_sub,← mul_sub]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

/-- The antiderivative sum in the original x variable. -/
def baseSum (x : ℝ) : ℝ := accumulate ramp (log x)

lemma baseSum_eq {y : ℝ} (hy : 0 < y) (hc : y ≤ c) :
    baseSum y = ∑ p ∈ ⌊c⌋₊.primesLE, weight p * kernel p y := by
  rw [baseSum,accumulate_eq (fun _ => ramp_zero) (log_le_log hy hc),exp_log (hy.trans_le hc)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  rw [ramp,kernel,neg_sub,exp_sub,exp_log hp₀,exp_log hy]

lemma primeSum_sub {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    primeSum q x = baseSum x - baseSum (x/q) := by
  rw [← sample_log hq hx,sample,baseSum,baseSum,log_div hx.ne' (by linarith : q ≠ 0)]

lemma triple_primeSum {q : ℝ} (hq : 1 < q) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    triple (primeSum q) a b c =
      triple baseSum a b c - q^2 * triple baseSum (a/q) (b/q) (c/q) := by
  have hq₀ : 0 < q := by linarith
  rw [← triple_scale _ _ _ _ hq₀,← triple_sub,triple,triple,primeSum_sub hq ha,
    primeSum_sub hq (ha.trans hab),primeSum_sub hq (ha.trans (hab.trans hbc))]

lemma triple_sum (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    triple baseSum a b c =
      ∑ p ∈ ⌊c⌋₊.primesLE, weight p * triple (kernel p) a b c := by
  rw [triple,baseSum_eq (ha.trans (hab.trans hbc)) le_rfl,
    baseSum_eq (ha.trans hab) hbc.le,baseSum_eq ha (hab.trans hbc).le,divided,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_div,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [triple,divided]
  ring

theorem triple_sandwich (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    moment a ≤ triple baseSum a b c ∧ triple baseSum a b c ≤ moment c := by
  have sub : ⌊a⌋₊.primesLE ⊆ ⌊c⌋₊.primesLE := by
    intro p hp
    obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono (hab.trans hbc).le),hr⟩
  have he (p : ℕ) (hp : p ∈ ⌊c⌋₊.primesLE) :
      weight p * (p:ℝ)^2 = ((p:ℝ)-1) * log p := by
    have hu : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    unfold weight
    field_simp
  have hn (p : ℕ) (hp : p ∈ ⌊c⌋₊.primesLE) : 0 ≤ weight p := by
    have hu : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (log_natCast_nonneg p)
  rw [triple_sum ha hab hbc,moment,moment]
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
      mul_nonneg (hn p hp) (triple_bounds ha hab hbc p).1)
    exact le_of_eq (Finset.sum_congr rfl fun p hp => by
      rw [triple_exact ha hab hbc ((Nat.le_floor_iff ha.le).mp (Nat.mem_primesLE.mp hp).1),
        he p (sub hp)])
  · exact Finset.sum_le_sum fun p hp => (mul_le_mul_of_nonneg_left
      (triple_bounds ha hab hbc p).2 (hn p hp)).trans_eq (he p hp)

end
end MathPapers.VonKochPrimeError.Single
