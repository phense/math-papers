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
