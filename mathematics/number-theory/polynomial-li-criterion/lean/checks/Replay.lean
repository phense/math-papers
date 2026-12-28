-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from the MertensFareyLi independent replay by Peter Hense.
import PolynomialLiCriterion
import PaperLib.Meta.Megatheorem
import Lean.Replay
import Lean

/-!
Replay the combined dependency closure of the audited definitions and theorems from a
trust-zero environment. Run after the default Lake build. The roots match checks/Axioms.lean. Only the canonical corollaries may use the named
RH pillar. Write the import map under .lake.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

namespace IndependentAudit
open Lean

private def roots : List Name := [
  `PolynomialLi.Universal,
  `PolynomialLi.FiniteTest,
  `PolynomialLi.finite_obstruction,
  `PolynomialLi.finiteTest_iff_modular,
  `PolynomialLi.universal_iff_modular,
  `PolynomialLi.sampling_iff_modular,
  `PolynomialLi.sampling_criterion,
  `PolynomialLi.polynomial_li_criterion,
  `PolynomialLi.polynomial_pos_of_rh,
  `PolynomialLi.sampling_failure,
  `PolynomialLi.polynomial_failure,
  `PolynomialLi.polynomial_limits,
  `PolynomialLi.modular_criterion,
  `PolynomialLi.modular_failure,
  `PolynomialLi.sextic_example,
  `PolynomialLi.iteratedDeriv_substitution,
  `PolynomialLi.liCoeff_eq_derivative_at_one,
  `PolynomialLi.Dominant,
  `PolynomialLi.Dominant.nonempty,
  `PolynomialLi.Dominant.pos,
  `PolynomialLi.Dominant.unique,
  `PolynomialLi.Admissible.exists_dominant,
  `PolynomialLi.Dominant.gap,
  `PolynomialLi.signal,
  `PolynomialLi.Dominant.unit,
  `PolynomialLi.Dominant.abs_signal,
  `PolynomialLi.Dominant.sum_eq,
  `PolynomialLi.Dominant.remainder,
  `PolynomialLi.Dominant.normalized,
  `PolynomialLi.Dominant.endpoint,
  `PolynomialLi.endpoint_example,
  `PolynomialLi.hits,
  `PolynomialLi.lowerDensity,
  `PolynomialLi.BoundedGaps.mono_eventually,
  `PolynomialLi.BoundedGaps.frequently,
  `PolynomialLi.BoundedGaps.blocks,
  `PolynomialLi.density_of_blocks,
  `PolynomialLi.BoundedGaps.positive,
  `PolynomialLi.simultaneous_returns,
  `PolynomialLi.square_recurrence,
  `PolynomialLi.BoundedGaps.symm_density,
  `PolynomialLi.translated_returns,
  `PolynomialLi.intersective_returns,
  `PolynomialLi.sampling_modular,
  `PolynomialLi.modular_multiset_criterion,
  `PolynomialLi.modular_multiset_failure,
  `PolynomialLi.sextic,
  `PolynomialLi.sextic_sampling,
  `PolynomialLi.ZeroSum,
  `PolynomialLi.Reflected,
  `PolynomialLi.points,
  `PolynomialLi.liSum,
  `PolynomialLi.admissible_points_iff,
  `PolynomialLi.reflected_disk_iff,
  `PolynomialLi.multiset_criterion,
  `PolynomialLi.multiset_failure,
  `PolynomialLi.StripFamily,
  `PolynomialLi.StripFamily.nonzero,
  `PolynomialLi.StripFamily.reflected,
  `PolynomialLi.Polygon.phase,
  `PolynomialLi.Polygon.norm_phase,
  `PolynomialLi.Polygon.phase_pow_ne,
  `PolynomialLi.Polygon.phase_nonreal,
  `PolynomialLi.Polygon.sum_powers,
  `PolynomialLi.Polygon.primary,
  `PolynomialLi.Polygon.transform_primary,
  `PolynomialLi.Polygon.primary_nonreal,
  `PolynomialLi.Polygon.radius,
  `PolynomialLi.Polygon.orbit,
  `PolynomialLi.Polygon.Idx,
  `PolynomialLi.Polygon.family,
  `PolynomialLi.Polygon.strip_family,
  `PolynomialLi.Polygon.off_line,
  `PolynomialLi.Polygon.sum_inv_powers,
  `PolynomialLi.Polygon.sum_transforms,
  `PolynomialLi.Polygon.liSum_eq_card,
  `PolynomialLi.profile,
  `PolynomialLi.Dominant.profile_returns,
  `PolynomialLi.Dominant.profile_error,
  `PolynomialLi.Dominant.profile_gaps,
  `PolynomialLi.Dominant.cluster_iff,
  `PolynomialLi.negativeRoot,
  `PolynomialLi.scaled_root_limit,
  `PolynomialLi.Dominant.uniform_upper,
  `PolynomialLi.Dominant.amplitude,
  `PolynomialLi.Dominant.root_limsup,
  `PolynomialLi.Failure,
  `PolynomialLi.Dominant.failure,
  `PolynomialLi.BoundedGaps,
  `PolynomialLi.boundedGaps_of_idempotents,
  `PolynomialLi.difference_degree,
  `PolynomialLi.tendsto_zpow_eval_idempotent,
  `PolynomialLi.polynomial_returns,
  `PolynomialLi.index,
  `PolynomialLi.index_pos_iff,
  `PolynomialLi.index_square,
  `PolynomialLi.index_tendsto,
  `PolynomialLi.Sampling,
  `PolynomialLi.sampling_polynomial,
  `PolynomialLi.sampling_square,
  `PolynomialLi.Test,
  `PolynomialLi.Bad,
  `PolynomialLi.Dominant.signal_returns,
  `PolynomialLi.Dominant.bad_gaps,
  `PolynomialLi.Dominant.bad_density,
  `PolynomialLi.Dominant.half_lt,
  `PolynomialLi.Dominant.not_test,
  `PolynomialLi.Admissible.test_iff,
  `PolynomialLi.zetaPoints,
  `PolynomialLi.liCoeff_eq,
  `PolynomialLi.zeta_disk_iff,
  `PolynomialLi.zeta_dominant,
  `PolynomialLi.square_failure,
  `PolynomialLi.square_criterion,
  `PolynomialLi.term,
  `PolynomialLi.coeff,
  `PolynomialLi.Admissible,
  `PolynomialLi.weight,
  `PolynomialLi.Admissible.weight_sum,
  `PolynomialLi.weight_nonneg,
  `PolynomialLi.geom_bound,
  `PolynomialLi.term_bound,
  `PolynomialLi.Admissible.finite_above,
  `PolynomialLi.Admissible.summable,
  `PolynomialLi.admissible_iff_two_terms,
  `MathPapers.MertensFareyLi.hasFPowerSeriesAt_liGeneratingFun,
  `MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv,
  `MathPapers.MertensFareyLi.liCoeff_succ_eq_iteratedDeriv_re,
  `MathPapers.MertensFareyLi.liZeroTransform,
  `MathPapers.MertensFareyLi.liComplexTerm,
  `MathPapers.MertensFareyLi.liZeroTransform_def,
  `MathPapers.MertensFareyLi.liZeroTransform_ne_zero,
  `MathPapers.MertensFareyLi.liZeroTransform_one_sub,
  `MathPapers.MertensFareyLi.liZeroTransform_conj,
  `MathPapers.MertensFareyLi.norm_sq_liZeroTransform,
  `MathPapers.MertensFareyLi.norm_liZeroTransform_eq_one_iff,
  `MathPapers.MertensFareyLi.one_lt_norm_liZeroTransform_iff,
  `PolynomialLi.Unconditional.polynomial_pos,
  `PolynomialLi.Unconditional.polynomial_test,
  `MathPapers.MertensFareyLi.liRealTerm,
  `MathPapers.MertensFareyLi.liCoeff,
  `MathPapers.MertensFareyLi.liGeneratingFun,
  `MathPapers.MertensFareyLi.riemannHypothesis_iff_forall_zetaZeroVal_re_eq_half,
  `MathPapers.MertensFareyLi.zeta_admissible,
  `MathPapers.MertensFareyLi.summable_liRealTerm,
  `MathPapers.MertensFareyLi.liCoeff_zero,
  `MathPapers.MertensFareyLi.liRealTerm_nonneg_of_norm_eq_one,
  `MathPapers.MertensFareyLi.liCoeff_pos_of_rh,
  `MathPapers.MertensFareyLi.liCoeff_nonneg_of_rh]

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
  let canonical := (`PolynomialLi.Unconditional).isPrefixOf root
  let empty := [`PolynomialLi.BoundedGaps, `PolynomialLi.Polygon.Idx].contains root
  let expected := if empty then [] else [`propext, `Classical.choice, `Quot.sound]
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
  m.getRoot == `PolynomialLiCriterion

private def audit (env : Environment) : IO Unit := do
  unless roots.eraseDups.length == roots.length do
    throw <| IO.userError "Duplicate audit column"
  let mut used : Proof := {}
  let mut columns : Array (Std.HashSet Name × Std.HashMap Name Nat) := #[]
  for root in roots do
    let loaded ← imports env root
    let canonical := (`PolynomialLi.Unconditional).isPrefixOf root
    unless canonical == loaded.contains `PolynomialLiCriterion.Unconditional do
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
  let nCanon := roots.countP ((`PolynomialLi.Unconditional).isPrefixOf ·)
  IO.println s!"Axioms checked for {roots.length-nCanon-2} standard, 2 axiom-free and {nCanon} canonical roots."
  replay used
  let mods := env.header.moduleNames.filter projectModule |>.qsort Name.lt
  IO.println s!"Verified {roots.length} declarations across {mods.size} local modules."
  IO.FS.withFile ".lake/PolynomialLiCriterion.tsv" .write fun out => do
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
