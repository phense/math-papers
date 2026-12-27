-- SPDX-License-Identifier: CC-BY-4.0
import MertensFareyLi
import PaperLib.Meta.Megatheorem
import Lean.Replay
import Lean

/-!
Replay the combined dependency closure of the audited definitions and theorems from a
trust-zero environment. Run after the default Lake build. The roots match the five groups of
#print axioms checks. Only the canonical corollaries may use the named
RH pillar. Write the import map under .lake.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

namespace IndependentAudit
open Lean

private def roots : List Name := [
  `MathPapers.MertensFareyLi.abel_sum_Icc,
  `MathPapers.MertensFareyLi.abel_sum_Ioc,
  `MathPapers.MertensFareyLi.abs_moebiusRecipPartialSum_le_of_abs_mertens_le,
  `MathPapers.MertensFareyLi.moebiusRecipPartialSum_isBigO_of_rh,
  `MathPapers.MertensFareyLi.abs_mertens_le_of_abs_moebiusRecipPartialSum_le,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_moebiusRecipPartialSum_isBigO,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_abs_moebiusRecipPartialSum_le,
  `MathPapers.MertensFareyLi.half_le_abscissaOfConv_moebius,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_abscissaOfConv_moebius_le_half,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_abscissaOfConv_moebius_eq_half,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_LSeriesConverges_moebius,
  `MathPapers.MertensFareyLi.squarefreeCount,
  `MathPapers.MertensFareyLi.squarefreeCount_def,
  `MathPapers.MertensFareyLi.squarefreeCount_eq_card_filter_squarefree,
  `MathPapers.MertensFareyLi.squarefreeCount_eq_sum_moebius_floor_div_sq,
  `MathPapers.MertensFareyLi.abs_squarefreeCount_sub_six_div_pi_sq_le_three_sqrt,
  `MathPapers.MertensFareyLi.squarefreeCount_error_isBigO_two_fifths_of_rh,
  `MathPapers.MertensFareyLi.exists_abs_squarefreeCount_sub_le_two_fifths_of_rh,
  `MathPapers.MertensFareyLi.fareyDelta,
  `MathPapers.MertensFareyLi.fareyL1Sum,
  `MathPapers.MertensFareyLi.fareyL2Sum,
  `MathPapers.MertensFareyLi.fareyContL1,
  `MathPapers.MertensFareyLi.fareyContL2,
  `MathPapers.MertensFareyLi.fareyDelta_zero,
  `MathPapers.MertensFareyLi.fareyDelta_fareyCard,
  `MathPapers.MertensFareyLi.fareyCount_one_eq_fareyCard,
  `MathPapers.MertensFareyLi.fareyCount_fareyElem,
  `MathPapers.MertensFareyLi.fareyDiscrepancy_fareyElem,
  `MathPapers.MertensFareyLi.abs_fareyDiscrepancy_inv_two_mul_ge,
  `MathPapers.MertensFareyLi.integral_bernoulli1_mul_bernoulli1,
  `MathPapers.MertensFareyLi.integral_fareyDiscrepancy,
  `MathPapers.MertensFareyLi.fareyContL2_eq_fareyCard_mul_fareyL2Sum_add,
  `MathPapers.MertensFareyLi.franel_identity,
  `MathPapers.MertensFareyLi.sum_exp_two_pi_I_coprime_div_eq_moebius,
  `MathPapers.MertensFareyLi.sum_exp_two_pi_I_fareyElem_eq_mertens,
  `MathPapers.MertensFareyLi.abs_mertens_le_two_pi_mul_fareyL1Sum,
  `MathPapers.MertensFareyLi.integral_fareyDiscrepancy_mul_exp,
  `MathPapers.MertensFareyLi.abs_mertens_le_two_pi_mul_fareyContL1,
  `MathPapers.MertensFareyLi.fareyL2Sum_isBigO_of_rh,
  `MathPapers.MertensFareyLi.fareyL1Sum_isBigO_of_rh,
  `MathPapers.MertensFareyLi.fareyContL2_isBigO_of_rh,
  `MathPapers.MertensFareyLi.fareyContL1_isBigO_of_rh,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_fareyL2Sum_isBigO,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_fareyL1Sum_isBigO,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_fareyContL2_isBigO,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_fareyContL1_isBigO,
  `MathPapers.MertensFareyLi.liZeroTransform,
  `MathPapers.MertensFareyLi.liComplexTerm,
  `MathPapers.MertensFareyLi.liRealTerm,
  `MathPapers.MertensFareyLi.liCoeff,
  `MathPapers.MertensFareyLi.liGeneratingFun,
  `MathPapers.MertensFareyLi.liZeroTransform_def,
  `MathPapers.MertensFareyLi.liZeroTransform_ne_zero,
  `MathPapers.MertensFareyLi.liZeroTransform_one_sub,
  `MathPapers.MertensFareyLi.liZeroTransform_conj,
  `MathPapers.MertensFareyLi.norm_sq_liZeroTransform,
  `MathPapers.MertensFareyLi.norm_liZeroTransform_eq_one_iff,
  `MathPapers.MertensFareyLi.one_lt_norm_liZeroTransform_iff,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half,
  `MathPapers.MertensFareyLi.abs_liRealTerm_le,
  `MathPapers.MertensFareyLi.summable_liRealTerm,
  `MathPapers.MertensFareyLi.liCoeff_zero,
  `MathPapers.MertensFareyLi.liCoeff_one_eq,
  `MathPapers.MertensFareyLi.liCoeff_one_eq_half_ramanujanTau,
  `MathPapers.MertensFareyLi.liCoeff_one_pos,
  `MathPapers.MertensFareyLi.liCoeff_one_gt_bound,
  `MathPapers.MertensFareyLi.liCoeff_one_lt_bound,
  `MathPapers.MertensFareyLi.liRealTerm_one_sub,
  `MathPapers.MertensFareyLi.liRealTerm_conj,
  `MathPapers.MertensFareyLi.tendsto_sum_liRealTerm_im_le,
  `MathPapers.MertensFareyLi.tendsto_sum_liRealTerm_norm_le,
  `MathPapers.MertensFareyLi.hasFPowerSeriesAt_liGeneratingFun,
  `MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv,
  `MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv_re,
  `MathPapers.MertensFareyLi.liRealTerm_nonneg_of_norm_eq_one,
  `MathPapers.MertensFareyLi.liCoeff_pos_of_rh,
  `MathPapers.MertensFareyLi.liCoeff_nonneg_of_rh,
  `MathPapers.MertensFareyLi.exists_liCoeff_lt_of_not_rh,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_liCoeff_nonneg,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_liCoeff_pos,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_bddBelow_liCoeff,
  `MathPapers.MertensFareyLi.riemannHypothesis_tfae,
  `MathPapers.MertensFareyLi.Unconditional.mertens_bound,
  `MathPapers.MertensFareyLi.Unconditional.moebiusRecipPartialSum_isBigO,
  `MathPapers.MertensFareyLi.Unconditional.abs_moebiusRecipPartialSum_le,
  `MathPapers.MertensFareyLi.Unconditional.abscissaOfConv_moebius_eq_half,
  `MathPapers.MertensFareyLi.Unconditional.LSeriesConverges_moebius,
  `MathPapers.MertensFareyLi.Unconditional.squarefreeCount_error_isBigO_two_fifths,
  `MathPapers.MertensFareyLi.Unconditional.exists_abs_squarefreeCount_sub_le_two_fifths,
  `MathPapers.MertensFareyLi.Unconditional.fareyL2Sum_isBigO,
  `MathPapers.MertensFareyLi.Unconditional.fareyL1Sum_isBigO,
  `MathPapers.MertensFareyLi.Unconditional.fareyContL2_isBigO,
  `MathPapers.MertensFareyLi.Unconditional.fareyContL1_isBigO,
  `MathPapers.MertensFareyLi.Unconditional.liCoeff_pos,
  `MathPapers.MertensFareyLi.Unconditional.liCoeff_nonneg,
  `MathPapers.MertensFareyLi.Unconditional.bddBelow_liCoeff]

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
  return env.header.moduleNames[i]!

private def importsOf (env : Environment) (m : Name) : IO (List Name) := do
  let some i := env.getModuleIdx? m | throw <| IO.userError s!"Unknown module {m}"
  return (env.header.moduleData[i]!.imports.toList.map (·.module)).eraseDups

private def imports (env : Environment) (root : Name) : IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [← owner env root]
  while let m :: rest := todo do
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    todo := (← importsOf env m) ++ todo
  return seen

private abbrev Proof := Std.HashMap Name ConstantInfo

private def pillar : Name := `PaperLib.RiemannZeta.re_eq_half_of_eq_zero

private def proof (env : Environment) (root : Name) : IO Proof := do
  let canonical := (`MathPapers.MertensFareyLi.Unconditional).isPrefixOf root
  let expected := [`propext, `Classical.choice, `Quot.sound]
  let k := env.toKernelEnv
  let mut seen : Proof := {}
  let mut todo := [root]
  let mut usedPillar := false
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    let some ci := k.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    if let .axiomInfo _ := ci then
      unless expected.contains n do
        unless canonical && megatheoremTheoremOfAxiom? env n == some pillar do
          throw <| IO.userError s!"Unexpected axiom {n} in {root}"
        unless ci.type == mkConst `RiemannHypothesis do
          throw <| IO.userError s!"Unexpected type of RH axiom {n}"
        usedPillar := true
    seen := seen.insert n ci
    if let .inductInfo val := ci then todo := val.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  for a in expected do
    unless seen.contains a do throw <| IO.userError s!"Missing expected axiom {a} in {root}"
  unless canonical == usedPillar && canonical == seen.contains pillar do
    throw <| IO.userError s!"Incorrect RH dependency in {root}"
  return seen

private def replay (used : Proof) : IO Unit := do
  -- Adding Quot creates its operations automatically.
  let start ← mkEmptyEnvironment (trustLevel := 0)
  let checked ← start.toKernelEnv.replay (used.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind)
  for (n, ci) in used do
    let some result := checked.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless result.type == ci.type do throw <| IO.userError s!"Type mismatch after replay: {n}"
  IO.println s!"Replayed {used.size} declarations from an empty kernel."

private def projectModule (m : Name) : Bool :=
  m.getRoot == `MertensFareyLi

private def audit (env : Environment) : IO Unit := do
  unless roots.eraseDups.length == roots.length do
    throw <| IO.userError "Duplicate audit column"
  let mut used : Proof := {}
  let mut columns : Array (Std.HashSet Name × Std.HashMap Name Nat) := #[]
  for root in roots do
    let loaded ← imports env root
    let canonical := (`MathPapers.MertensFareyLi.Unconditional).isPrefixOf root
    unless canonical == loaded.contains `PaperLib.NumberTheory.LSeries.RiemannHypothesis do
      throw <| IO.userError s!"Incorrect RH module import for {root}"
    let deps ← proof env root
    let mut counts : Std.HashMap Name Nat := {}
    for (n, ci) in deps do
      let m ← owner env n
      unless loaded.contains m do throw <| IO.userError s!"{n} outside imports of {root}"
      counts := counts.insert m (counts.getD m 0 + 1)
      used := used.insert n ci
    if columns.size % 20 == 0 then IO.println s!"Checked {columns.size+1}/{roots.length}, {root}"
    columns := columns.push (loaded, counts)
  let nCanon := roots.countP ((`MathPapers.MertensFareyLi.Unconditional).isPrefixOf ·)
  IO.println s!"Axioms checked for {roots.length-nCanon} standard and {nCanon} canonical roots."
  replay used
  let mods := env.header.moduleNames.filter projectModule |>.qsort Name.lt
  IO.println s!"Verified {roots.length} declarations across {mods.size} local modules."
  IO.FS.withFile ".lake/MertensFareyLi.tsv" .write fun out => do
    let labels := ["module"] ++ roots.map toString ++ ["direct_imports"]
    out.putStrLn (String.intercalate "\t" labels)
    for m in mods do
      let fields := columns.toList.map fun (loaded, counts) =>
        if loaded.contains m then toString (counts.getD m 0) else "-"
      let direct := (← importsOf env m).filter (· != `Init)
      let names := String.intercalate " " (direct.map toString)
      out.putStrLn (String.intercalate "\t" (m.toString :: fields ++ [names]))

run_cmd do audit (← getEnv)

end IndependentAudit
