-- SPDX-License-Identifier: CC-BY-4.0
import FiniteBandFourierOptimization
import Lean.Replay
import Lean

/-!
Replay the combined dependency closure of the audited theorems from a
trust-zero environment. The printed types and axiom lists can also be
requested separately with checks/Axioms.lean. Run this file after the
default Lake build. The generated import map is written under .lake.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

namespace IndependentAudit
open Lean

private def roots : List Name := [
  `MathPapers.FiniteBandFourierOptimization.full_minimum,
  `MathPapers.FiniteBandFourierOptimization.Best.minimum_eq,
  `MathPapers.FiniteBandFourierOptimization.Plane.compact_minorant,
  `MathPapers.FiniteBandFourierOptimization.Plane.short_lower,
  `MathPapers.FiniteBandFourierOptimization.Fejer.real_average,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.exists_solution,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.exact_sizes,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.common_support,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.support_bounds,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.linear_size,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.concentration,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Solves.concentration,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.shared_data,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Solves.initial_bound,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.price_interval,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Priced.discount,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Priced.phase_area,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Priced.wall,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.stationary_count,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.Priced.finite_contacts,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.family_exists,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.relative_derivative,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.normalized_price,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.terminal_lipschitz,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.selection_lipschitz,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.finite_reconstruction,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.terminal_formula,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.reconstruction,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.reconstruct_minimum,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.selection_tail,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.tail_bounds,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.terminal_reconstruction,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.terminal_limit,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.progression_bracket,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.GeometricData.bracket,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.GeometricData.error,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.approximate_geometric,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.GridData.bracket,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.GridData.error,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.GridData.balanced,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.endpoint_stability,
  `MathPapers.FiniteBandFourierOptimization.Cutoff.approximate_grid]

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

private def proof (env : Environment) (root : Name) : IO Proof := do
  let expected := [`propext, `Classical.choice, `Quot.sound]
  let k := env.toKernelEnv
  let mut seen : Proof := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    let some ci := k.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if n.toString.contains "RiemannHypothesis" then
      throw <| IO.userError s!"Unexpected hypothesis {n} in {root}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    if let .axiomInfo _ := ci then
      unless expected.contains n do throw <| IO.userError s!"Unexpected axiom {n} in {root}"
    seen := seen.insert n ci
    -- Replay needs every member of a mutual inductive block.
    if let .inductInfo val := ci then todo := val.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  for a in expected do
    unless seen.contains a do throw <| IO.userError s!"Missing expected axiom {a} in {root}"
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
  m.getRoot == `FiniteBandFourierOptimization

private def checkImports (loaded : Std.HashSet Name) : IO Unit := do
  for m in loaded do
    if [`OneSidedSmoothing, `SmoothingResearch, `OAI, `LindelofHypothesis, `VonKochPrimeError,
        `PaperLib.NumberTheory.LSeries.RiemannHypothesis,
        `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis].any (·.isPrefixOf m) then
      throw <| IO.userError s!"Unexpected import {m}"

private def audit (env : Environment) : IO Unit := do
  unless roots.eraseDups.length == roots.length do
    throw <| IO.userError "Duplicate audit column"
  checkImports (Std.HashSet.ofList env.header.moduleNames.toList)
  let mut used : Proof := {}
  let mut columns := #[]
  for root in roots do
    let loaded ← imports env root
    checkImports loaded
    let deps ← proof env root
    let mut counts : Std.HashMap Name Nat := {}
    for (n, ci) in deps do
      let m ← owner env n
      unless loaded.contains m do throw <| IO.userError s!"{n} outside imports of {root}"
      counts := counts.insert m (counts.getD m 0 + 1)
      used := used.insert n ci
    IO.println s!"{root}: {loaded.size} modules, {deps.size} declarations from {counts.size} modules."
    let ms := loaded.toList
    let owners := counts.keys
    let groups := (ms.map Name.getRoot).eraseDups.mergeSort Name.lt
    let totals := groups.map fun g =>
      let n := ms.countP (·.getRoot == g)
      let u := owners.countP (·.getRoot == g)
      s!"{g} {u}/{n}"
    IO.println ("  Used/imported modules: " ++ String.intercalate ", " totals)
    columns := columns.push (loaded, counts)
  replay used
  let mods := env.header.moduleNames.filter projectModule |>.qsort Name.lt
  IO.println s!"Verified {roots.length} theorems across {mods.size} local modules."
  IO.FS.withFile ".lake/IndependentModules.tsv" .write fun out => do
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
