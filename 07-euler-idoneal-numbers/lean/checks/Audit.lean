import EulerIdonealNumbers

#print axioms Erdos985.Analytic.bach_principal_of_GRH
#print axioms Weinberger.bach_primitive_of_GRH
#print axioms PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero
#print axioms MathPapers.EulerIdonealNumbers.Witness.bound
#print axioms MathPapers.EulerIdonealNumbers.hasWitness_iff
#print axioms MathPapers.EulerIdonealNumbers.idoneal_iff
#print axioms MathPapers.EulerIdonealNumbers.not_idoneal_of_dvd
#print axioms MathPapers.EulerIdonealNumbers.euler_length
#print axioms MathPapers.EulerIdonealNumbers.euler_nodup
#print axioms MathPapers.EulerIdonealNumbers.classification_initial
#print axioms MathPapers.EulerIdonealNumbers.idoneal_of_mem
#print axioms MathPapers.EulerIdonealNumbers.classification_below
#print axioms MathPapers.EulerIdonealNumbers.classification
#print axioms MathPapers.EulerIdonealNumbers.idoneal_iff_ambiguous
#print axioms MathPapers.EulerIdonealNumbers.idoneal_iff_pic
#print axioms MathPapers.EulerIdonealNumbers.Idoneal.nonsquare
#print axioms MathPapers.EulerIdonealNumbers.of_triples
#print axioms MathPapers.EulerIdonealNumbers.triples_of_mem
#print axioms MathPapers.EulerIdonealNumbers.euler_eq_known
#print axioms MathPapers.EulerIdonealNumbers.weight_nonneg
#print axioms MathPapers.EulerIdonealNumbers.prime_power_bound
#print axioms MathPapers.EulerIdonealNumbers.nonvanishing_of_grh
#print axioms MathPapers.EulerIdonealNumbers.splitWeight_inequality
#print axioms MathPapers.EulerIdonealNumbers.splitWeight_lower
#print axioms MathPapers.EulerIdonealNumbers.exists_split_of_grh
#print axioms MathPapers.EulerIdonealNumbers.not_idoneal_of_ge_fourth_power
#print axioms MathPapers.EulerIdonealNumbers.not_idoneal_of_large
#print axioms MathPapers.EulerIdonealNumbers.classification_of_grh
#print axioms MathPapers.EulerIdonealNumbers.triples_iff_of_grh
#print axioms MathPapers.EulerIdonealNumbers.triples_classification_of_grh
#print axioms MathPapers.EulerIdonealNumbers.completeness_of_grh
#print axioms MathPapers.EulerIdonealNumbers.rounding_example
#print axioms MathPapers.EulerIdonealNumbers.pic_iff_of_grh
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.splitWeight_lower
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.exists_split
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.not_idoneal_of_ge_fourth_power
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.classification
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.triples_iff
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.triples_classification
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.completeness
#print axioms MathPapers.EulerIdonealNumbers.Unconditional.pic_iff

#print axioms MathPapers.EulerIdonealNumbers.Idoneal.reflection
#print axioms MathPapers.EulerIdonealNumbers.Idoneal.div_four
#print axioms MathPapers.EulerIdonealNumbers.Idoneal.squarefree
#print axioms MathPapers.EulerIdonealNumbers.Idoneal.reduce
#print axioms MathPapers.EulerIdonealNumbers.Central.kernel_le_exp
#print axioms MathPapers.EulerIdonealNumbers.Central.convex_kernel
#print axioms MathPapers.EulerIdonealNumbers.Central.mono_kernel
#print axioms MathPapers.EulerIdonealNumbers.Central.convex_signs
#print axioms MathPapers.EulerIdonealNumbers.Central.spread
#print axioms MathPapers.EulerIdonealNumbers.Central.signs_mono
#print axioms MathPapers.EulerIdonealNumbers.Central.signs_le
#print axioms MathPapers.EulerIdonealNumbers.Central.signs_append_pos
#print axioms MathPapers.EulerIdonealNumbers.Central.balance_two
#print axioms MathPapers.EulerIdonealNumbers.Central.balance_three
#print axioms MathPapers.EulerIdonealNumbers.Central.evalSigns_eq
#print axioms MathPapers.EulerIdonealNumbers.Central.even_bound
#print axioms MathPapers.EulerIdonealNumbers.Central.odd_bound
#print axioms MathPapers.EulerIdonealNumbers.Central.kernel_le_term
#print axioms MathPapers.EulerIdonealNumbers.Central.score_le_theta
#print axioms MathPapers.EulerIdonealNumbers.Central.centralSign_of_grh
#print axioms MathPapers.EulerIdonealNumbers.Central.positive_of_counterexample
#print axioms MathPapers.EulerIdonealNumbers.Central.sharp_bounds
#print axioms MathPapers.EulerIdonealNumbers.Central.exclusion

-- Check the last entry, its neighbours and both sides of the analytic cutoff.
open MathPapers.EulerIdonealNumbers

example : Idoneal 1848 := idoneal_of_mem (by decide)
example : ¬ Idoneal 1847 := mt (classification (by decide : 1847 < 10 ^ 8)).mp (by decide)
example : ¬ Idoneal 1849 := mt (classification (by decide : 1849 < 10 ^ 8)).mp (by decide)
example : ¬ Idoneal 99999999 := mt (classification (by decide : 99999999 < 10 ^ 8)).mp (by decide)
example (h : GeneralizedRiemannHypothesis) : ¬ Idoneal 100000000 :=
  not_idoneal_of_large h le_rfl
example : _root_.Idoneal.IdonealCompletenessStatement := Unconditional.completeness

example : ¬ Idoneal 1336335 := mt (classification_below (by decide : 1336335 < 34 ^ 4)).mp (by decide)
example (h : GeneralizedRiemannHypothesis) : ¬ Idoneal 1336336 :=
  not_idoneal_of_ge_fourth_power h le_rfl

-- The comparison with the central value remains an explicit argument.
example (h : GeneralizedRiemannHypothesis) (hc : Central.Comparison)
    {n : ℕ} (hn : 1848 < n) : ¬ Idoneal n := Central.exclusion h hc hn
example : Idoneal 462 := idoneal_of_mem (by decide)
example : Idoneal 1365 := idoneal_of_mem (by decide)

-- Rational lower bounds in the central-value table, in thousandths.
open MathPapers.EulerIdonealNumbers.Central in
example : ([
    ([693,2639,2639], 0, 1315),
    ([693,1098,1609,3135], 0, 1502),
    ([693,1098,1945,2833], 0, 1076),
    ([693,1098,2397,2564], 0, 2431),
    ([693,1609,1945,2397], 0, 78),
    ([693,1098,1609,1945,2397], 0, 5818),
    ([693,2397,2397,2397], -694, 3087),
    ([693,1098,1609,1945,2833], -694, 124),
    ([693,1098,1609,2397,2564], -694, 2517),
    ([693,1098,1609,1945,2397,2564], -694, 40029)] : List (List ℤ × ℤ × ℤ)).all
    (fun (xs,s,b) ↦ decide (b * 360 * 4000^6 < 1000 * evalSigns xs s)) = true := by
  decide +kernel
