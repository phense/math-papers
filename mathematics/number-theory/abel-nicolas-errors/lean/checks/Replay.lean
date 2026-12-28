-- SPDX-License-Identifier: CC-BY-4.0
import AbelNicolasErrors
import PaperLib.Meta.Megatheorem
import Lean.Replay
import Lean

/-!
Adapted from the CC-BY-4.0 audit in Peter Hense’s Farey fourth moment package.
Replay the combined dependency closure of the audited theorems from a
trust-zero environment. Run after the default Lake build. The roots match the groups of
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
  `MathPapers.AbelNicolas.counting_formula,
  `MathPapers.AbelNicolas.product_formula,
  `MathPapers.AbelNicolas.abel_rate,
  `MathPapers.AbelNicolas.multiplier_forward,
  `MathPapers.AbelNicolas.multiplier_unit,
  `MathPapers.AbelNicolas.abel_sum,
  `MathPapers.AbelNicolas.nicolas_sum,
  `MathPapers.AbelNicolas.profile_recovery,
  `MathPapers.AbelNicolas.weight_int,
  `MathPapers.AbelNicolas.weighted_identity,
  `MathPapers.AbelNicolas.weighted_bound,
  `MathPapers.AbelNicolas.weighted_rate,
  `MathPapers.AbelNicolas.future_X_int,
  `MathPapers.AbelNicolas.forward_rate,
  `MathPapers.AbelNicolas.forward_stability,
  `MathPapers.AbelNicolas.nicolas_rate,
  `MathPapers.AbelNicolas.window_bound,
  `MathPapers.AbelNicolas.constant_loss,
  `MathPapers.AbelNicolas.finite_forward,
  `MathPapers.AbelNicolas.finite_inverse,
  `MathPapers.AbelNicolas.tail_primitive,
  `MathPapers.AbelNicolas.past_integrable,
  `MathPapers.AbelNicolas.past_identity,
  `MathPapers.AbelNicolas.discrepancy_bound,
  `MathPapers.AbelNicolas.past_bound,
  `MathPapers.AbelNicolas.past_rate,
  `MathPapers.AbelNicolas.joint_mean,
  `MathPapers.AbelNicolas.joint_distribution,
  `MathPapers.AbelNicolas.support_eq,
  `MathPapers.AbelNicolas.means,
  `MathPapers.AbelNicolas.variances,
  `MathPapers.AbelNicolas.cross_series,
  `MathPapers.AbelNicolas.conjugate_bound,
  `MathPapers.AbelNicolas.sixth_bounds,
  `MathPapers.AbelNicolas.covariance_zero,
  `MathPapers.AbelNicolas.correlation_zero,
  `MathPapers.AbelNicolas.correlation_bounds,
  `MathPapers.AbelNicolas.lag_formula,
  `MathPapers.AbelNicolas.equal_autocovariance,
  `MathPapers.AbelNicolas.cross_deriv,
  `MathPapers.AbelNicolas.lag_derivative,
  `MathPapers.AbelNicolas.lag_direction,
  `MathPapers.AbelNicolas.square_gap,
  `MathPapers.AbelNicolas.mean_square_gap,
  `MathPapers.AbelNicolas.window_deviation,
  `MathPapers.AbelNicolas.omitted_tail,
  `MathPapers.AbelNicolas.future_residual,
  `MathPapers.AbelNicolas.past_residual,
  `MathPapers.AbelNicolas.gap_persists,
  `MathPapers.AbelNicolas.short_windows_fail,
  `MathPapers.AbelNicolas.short_windows_fail_of_deficit,
  `MathPapers.AbelNicolas.sharp_windows,
  `MathPapers.AbelNicolas.results_of_rh,
  `MathPapers.VonKochPrimeError.rh_from_prime_sums,
  `MathPapers.AbelNicolas.FromPrimes.results,
  `MathPapers.AbelNicolas.Canonical.results]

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
  let canonical := (`MathPapers.AbelNicolas.Canonical).isPrefixOf root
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
  m.getRoot == `AbelNicolasErrors

private def audit (env : Environment) : IO Unit := do
  unless roots.eraseDups.length == roots.length do
    throw <| IO.userError "Duplicate audit column"
  let mut used : Proof := {}
  let mut columns : Array (Std.HashSet Name × Std.HashMap Name Nat) := #[]
  for root in roots do
    let loaded ← imports env root
    let deps ← proof env root
    let mut counts : Std.HashMap Name Nat := {}
    for (n, ci) in deps do
      let m ← owner env n
      unless loaded.contains m do throw <| IO.userError s!"{n} outside imports of {root}"
      counts := counts.insert m (counts.getD m 0 + 1)
      used := used.insert n ci
    if columns.size % 20 == 0 then IO.println s!"Checked {columns.size+1}/{roots.length}, {root}"
    columns := columns.push (loaded, counts)
  let nCanon := roots.countP ((`MathPapers.AbelNicolas.Canonical).isPrefixOf ·)
  IO.println s!"Axioms checked for {roots.length-nCanon} standard and {nCanon} canonical roots."
  replay used
  let mods := env.header.moduleNames.filter projectModule |>.qsort Name.lt
  IO.println s!"Verified {roots.length} theorems across {mods.size} local modules."
  IO.FS.withFile ".lake/AbelNicolasModules.tsv" .write fun out => do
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
