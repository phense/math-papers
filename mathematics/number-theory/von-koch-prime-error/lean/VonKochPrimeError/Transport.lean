module

public import VonKochPrimeError.Rate
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transport from the Chebyshev function to logarithmic prime sums

A prime p occupies the interval from θ(p) − log p to θ(p). A relative
error bound on θ controls the displacement after taking logarithms.
The resulting comparison is uniform over all admissible windows.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory Chebyshev
open scoped Topology Classical
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

/-- Pack finitely many intervals with disjoint interiors. -/
private theorem pack_integrals {α : Type*} (s : Finset α)
    {l r : α → ℝ} {a b : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hab : a ≤ b) (hi : ∀ i ∈ s, a ≤ l i ∧ l i < r i ∧ r i ≤ b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∑ i ∈ s, (∫ t in l i..r i, f t) ≤ ∫ t in a..b, f t := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact intervalIntegral.integral_nonneg hab fun t _ => hn t
    obtain ⟨i,hi',hmax⟩ := s.exists_max_image r h
    obtain ⟨hl,hlr,hr⟩ := hi i hi'
    have hsub : ∀ j ∈ s.erase i, a ≤ l j ∧ l j < r j ∧ r j ≤ l i := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      obtain ⟨hl',hlt,_⟩ := hi j hj
      refine ⟨hl',hlt,(hd j hj i hi' hne).resolve_right ?_⟩
      exact not_le.mpr (hlt.trans_le (hmax j hj))
    rw [← sum_erase_add _ _ hi']
    have hsum := ih (s.erase i) (erase_ssubset hi') hl hsub fun j hj k hk =>
      hd j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    refine (add_le_add_left hsum _).trans ?_
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
    exact intervalIntegral.integral_mono_interval le_rfl (hl.trans hlr.le) hr
      (Eventually.of_forall hn) (hc.intervalIntegrable ..)

private theorem window_continuous {P : ℝ} {W : ℝ → ℝ} (hw : LogWindow P W) :
    Continuous W := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  have hy := hw.lip y x
  rw [abs_sub_comm y x] at hy
  exact abs_le.mpr ⟨by linarith,by linarith [hw.lip x y]⟩

/-- Finite periodization inequalities already control the mass over
every finite interval. No decay or compact support is assumed. -/
theorem window_mass {P a b : ℝ} {W : ℝ → ℝ} (hp : 0 < P) (hw : LogWindow P W)
    (hab : a ≤ b) : (∫ t in a..b, W t) ≤ P := by
  have hc := window_continuous hw
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/P)
  have he : b ≤ a + n * P := by linarith [(div_lt_iff₀ hp).mp hn]
  let g (i : ℕ) (t : ℝ) := W (t + i * P)
  have hg (i : ℕ) : Continuous (g i) := hc.comp (continuous_id.add continuous_const)
  have hs (x : ℝ) : ∑ i ∈ Finset.range n, g i x ≤ 1 := by
    have hu := hw.periodize x ((Finset.range n).image (fun i : ℕ => (i : ℤ)))
    rw [Finset.sum_image (Nat.cast_injective (R := ℤ)).injOn] at hu
    simpa only [g,Int.cast_natCast] using hu
  let e (i : ℕ) := a + i*P
  calc
    _ ≤ ∫ t in a..a + n*P, W t := intervalIntegral.integral_mono_interval le_rfl hab he
      (Eventually.of_forall hw.nonneg) (hc.intervalIntegrable ..)
    _ = ∑ i ∈ Finset.range n, ∫ t in e i..e (i+1), W t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun _ _ => hc.intervalIntegrable ..]
      simp [e]
    _ = ∫ t in a..a+P, ∑ i ∈ Finset.range n, g i t := by
      rw [intervalIntegral.integral_finsetSum fun i _ => (hg i).intervalIntegrable ..]
      refine sum_congr rfl fun i _ => ?_
      unfold g e
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      push_cast
      ring
    _ ≤ ∫ _ in a..a+P, (1:ℝ) := intervalIntegral.integral_mono_on (by linarith)
      ((continuous_finsetSum _ (fun i _ => hg i)).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) fun x _ => hs x
    _ = P := by simp


/-- Both ends of the interval for a prime remain close to log p. -/
private theorem log_displacement {x y η : ℝ} (hx : 0 < x) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hy : |y-x| ≤ η*x) : 0 < y ∧ |log y - log x| ≤ 2*η := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h : x/2 ≤ y := by linarith [mul_le_mul_of_nonneg_right hη' hx.le]
  have hp : 0 < y := by linarith
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · have hh := log_le_sub_one_of_pos (div_pos hx hp)
    rw [log_div hx.ne' hp.ne'] at hh
    have hu' : x/y ≤ 1+2*η := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left h hη]
    linarith
  · have hh := log_le_sub_one_of_pos (div_pos hp hx)
    rw [log_div hp.ne' hx.ne'] at hh
    have hu' : y/x ≤ 1+η := by rw [div_le_iff₀ hx]; linarith
    linarith

private theorem theta_order {p q : Nat.Primes} (hlt : p.val < q.val) :
    theta p.val ≤ theta q.val - log q.val := by
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,le_sub_iff_add_le]
  have hq : q.val ∈ q.val.primesLE := Nat.mem_primesLE.mpr ⟨le_rfl,q.prop⟩
  rw [← sum_erase_add _ _ hq]
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hn
    exact mem_erase.mpr ⟨(hle.trans_lt hlt).ne,Nat.mem_primesLE.mpr ⟨hle.trans hlt.le,hp⟩⟩
  · intro n hn _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (mem_of_mem_erase hn)).2.one_lt.le)

private def leftEnd (p : Nat.Primes) : ℝ := log (theta p.val - log p.val)
private def rightEnd (p : Nat.Primes) : ℝ := log (theta p.val)

private theorem theta_cell {p : Nat.Primes} {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (herr : |theta p.val - p.val| + log p.val ≤ η*p.val) :
    0 < theta p.val - log p.val ∧ leftEnd p < rightEnd p ∧
    log p.val - 2*η ≤ leftEnd p ∧ rightEnd p ≤ log p.val + 2*η ∧
    primeLogWeight p ≤ (1+η) * (rightEnd p - leftEnd p) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hl : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  have he : |theta p.val - log p.val - p.val| ≤ η*p.val := by
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (by rw [abs_of_pos hl]; exact herr)
  obtain ⟨ht,hd⟩ := log_displacement hp hη hη' he
  obtain ⟨ht',hd'⟩ := log_displacement hp hη hη' (show |theta p.val - p.val| ≤ η*p.val by
    linarith)
  unfold leftEnd rightEnd
  refine ⟨ht,log_lt_log ht (sub_lt_self _ hl),by linarith [(abs_le.mp hd).1],
    by linarith [(abs_le.mp hd').2],?_⟩
  have hm := log_le_sub_one_of_pos (div_pos ht ht')
  rw [log_div ht.ne' ht'.ne',sub_div,div_self ht'.ne'] at hm
  refine (primeLogWeight_le p).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (show log p.val / theta p.val ≤
      log (theta p.val) - log (theta p.val - log p.val) by linarith) (by linarith : 0 ≤ 1+η)))
  rw [← mul_div_assoc,div_le_div_iff₀ hp ht']
  have ht'' : theta p.val ≤ (1+η)*p.val := by linarith [le_abs_self (theta p.val-p.val)]
  linarith [mul_le_mul_of_nonneg_left ht'' hl.le]


/-- Local comparison, requiring information on θ only at primes that
can actually contribute. This includes the hard cutoff at both ends. -/
theorem primeSample_le_of_theta {P T u R η : ℝ} (hp : 0 < P) (hR : 0 ≤ R)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (herr : ∀ p : Nat.Primes, |log p.val - T + u| ≤ R →
      |theta p.val - p.val| + log p.val ≤ η*p.val)
    {W : ℝ → ℝ} (hw : LogWindow P W) :
    primeSample W T u R ≤ (1+η) * (P + (2*R+2) * (2*η)) := by
  let S := {p : Nat.Primes | |log p.val - T + u| ≤ R}
  have hfin : S.Finite := by
    refine ((Set.finite_Iic ⌊exp (R+T-u)⌋₊).preimage
      Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp'
    have h : |log p.val - T + u| ≤ R := hp'
    apply Nat.le_floor
    rw [← log_le_iff_le_exp (by exact_mod_cast p.prop.pos)]
    linarith [le_abs_self (log p.val - T + u)]
  let s := hfin.toFinset
  have hs (p) : p ∈ s ↔ |log p.val - T + u| ≤ R := hfin.mem_toFinset
  let l (p : Nat.Primes) := leftEnd p - T + u
  let r (p : Nat.Primes) := rightEnd p - T + u
  let f (t : ℝ) := W t + 2*η
  have hc : Continuous f := (window_continuous hw).add continuous_const
  have hn : ∀ t, 0 ≤ f t := fun t => add_nonneg (hw.nonneg _) (by positivity)
  have hc' (p) (h : p ∈ s) := theta_cell hη hη' (herr p ((hs p).mp h))
  have hi : ∀ p ∈ s, -R-1 ≤ l p ∧ l p < r p ∧ r p ≤ R+1 := by
    intro p h
    obtain ⟨_,hlt,hl,hr,_⟩ := hc' p h
    obtain ⟨hl',hr'⟩ := abs_le.mp ((hs p).mp h)
    unfold l r
    exact ⟨by linarith,by linarith,by linarith⟩
  have ho {p q : Nat.Primes} (h : p ∈ s) (hlt : p.val < q.val) : r p ≤ l q := by
    have hh : 0 < theta p.val := (hc' p h).1.trans (sub_lt_self _
      (log_pos (by exact_mod_cast p.prop.one_lt)))
    unfold r l rightEnd leftEnd
    linarith [log_le_log hh (theta_order hlt)]
  have hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i := by
    intro i hi' j hj' hne
    rcases lt_or_gt_of_ne (Nat.Primes.coe_nat_injective.ne hne) with h|h
    · exact Or.inl (ho hi' h)
    · exact Or.inr (ho hj' h)
  have hab : -R-1 ≤ R+1 := by linarith
  have hval (p : Nat.Primes) (h : p ∈ s) :
      sampleTerm W T u R p ≤ (1+η) * ∫ t in l p..r p, f t := by
    obtain ⟨_,hlt,hl,hr,hweight⟩ := hc' p h
    let x := log p.val - T + u
    have hw' : ∀ t ∈ Set.Icc (l p) (r p), W x ≤ f t := by
      intro t ht
      refine (hw.lip x t).trans (add_le_add_right ?_ _)
      obtain ⟨hl',hr'⟩ := ht
      unfold l at hl'
      unfold r at hr'
      unfold x
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hint := intervalIntegral.integral_mono_on (μ := volume) (hi p h).2.1.le
      (continuous_const.intervalIntegrable ..) (hc.intervalIntegrable ..) hw'
    rw [intervalIntegral.integral_const,smul_eq_mul] at hint
    rw [sampleTerm,ite_eq_left ((hs p).mp h)]
    refine (mul_le_mul_of_nonneg_right hweight (hw.nonneg _)).trans ?_
    rw [mul_assoc, ← show r p - l p = rightEnd p - leftEnd p by unfold r l; ring]
    exact mul_le_mul_of_nonneg_left hint (by positivity)
  have hm := pack_integrals s hc hn hab hi hd
  calc
    _ = ∑ p ∈ s, sampleTerm W T u R p := by
      apply tsum_eq_sum
      intro p h
      simp only [sampleTerm,ite_eq_right (mt (hs p).mpr h),mul_zero]
    _ ≤ ∑ p ∈ s, (1+η) * ∫ t in l p..r p, f t := sum_le_sum hval
    _ ≤ (1+η) * ∫ t in -R-1..R+1, f t := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      unfold f
      rw [intervalIntegral.integral_add ((window_continuous hw).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [window_mass hp hw hab]) (by positivity)


/-- A regular band contains a dilation with a positive power of room
to spare at the top. This yields a strict saving even at the boundary
of the zero-free half-plane. -/
theorem regular_dilation {b J : ℕ} (hb : 1 < b) (hJ : 0 < J)
    {k : ℝ} (hk : 0 < k) {H : Band} (h : RegularH b (b^J) k H) :
    ∃ s ∈ H.carrier, log s ≤ (1-k^2*J)*log b := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hl := log_pos hb'
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hcard := h.le_card
  rw [Nat.cast_pow,log_pow] at hcard
  have hpos : (0:ℝ) < H.intervals.card := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨i,hi,hmin⟩ := H.intervals.exists_min_image (fun i => log i.1)
    (Finset.card_pos.mp (by exact_mod_cast hpos))
  have hmem : i.1 ∈ H.carrier := H.interval_subset hi ⟨le_rfl,(H.lt i hi).le⟩
  have hbound : log i.1 ≤ log b := log_le_log (H.pos i hi) (h.subset hmem).2
  have hsub : ∀ j ∈ H.intervals, log i.1 ≤ log j.1 ∧ log j.1 < log j.2 ∧ log j.2 ≤ log b := by
    intro j hj'
    have hm : j.2 ∈ H.carrier := H.interval_subset hj' ⟨(H.lt j hj').le,le_rfl⟩
    exact ⟨hmin j hj',log_lt_log (H.pos j hj') (H.lt j hj'),
      log_le_log (H.pos_of_mem hm) (h.subset hm).2⟩
  have hd : ∀ j ∈ H.intervals, ∀ m ∈ H.intervals, j ≠ m →
      log j.2 ≤ log m.1 ∨ log m.2 ≤ log j.1 := by
    intro j hj' m hm hne
    exact (H.separated j hj' m hm hne).imp
      (log_le_log ((H.pos j hj').trans (H.lt j hj')))
      (log_le_log ((H.pos m hm).trans (H.lt m hm)))
  have hpack := pack_integrals H.intervals (f := fun _ => 1) continuous_const
    (fun _ => zero_le_one) hbound hsub hd
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hpack
  have hlen := (sum_le_sum h.length).trans hpack
  rw [sum_const,nsmul_eq_mul] at hlen
  refine ⟨i.1,hmem,?_⟩
  unfold Band.card at hcard
  linarith [mul_le_mul_of_nonneg_right hcard hk.le]

end
end MathPapers.VonKochPrimeError
