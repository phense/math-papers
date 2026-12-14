import Lean.Replay
import Lean
import VonKochPrimeError

/-!
Run from the package root after building. Include the logical declarations of
every project source module. Require the proof of RH to use the prime
test, its two dilations, and both arithmetic and geometric comparisons.
Check their transitive dependencies in the kernel view, including private
lemmas, without using the imported axiom cache. Replay the union once.
-/

open Lean

namespace PackageProofs

private def sources : IO NameSet := do
  let mut names : NameSet := {}
  names := names.insert (← moduleNameOfFileName "VonKochPrimeError.lean" none)
  for p in ← (System.FilePath.mk "VonKochPrimeError").walkDir do
    if p.extension == some "lean" then
      names := names.insert (← moduleNameOfFileName p none)
  return names

private def roots (env : Environment) : IO (List Name) := do
  let expected ← sources
  let mut todo := []
  let mut covered : NameSet := {}
  let mut proofs : NameSet := {}
  let mut applications := 0
  let mut spectral := 0
  for m in [`PaperLib.NumberTheory.LSeries.RiemannHypothesis,
            `PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis] do
    if env.header.moduleNames.contains m then throw <| IO.userError s!"Unexpected import {m}"
  for m in env.header.moduleNames, modData in env.header.moduleData do
    if !(`VonKochPrimeError).isPrefixOf m then continue
    unless expected.contains m do throw <| IO.userError s!"No source for {m}"
    covered := covered.insert m
    for ci in modData.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Axiom {ci.name} in {m}"
      if ci.name.getPrefix == `MathPapers.VonKochPrimeError.Unconditional then
        unless ci.getUsedConstantsAsSet.contains `MathPapers.VonKochPrimeError.rh_from_prime_sums do
          throw <| IO.userError s!"{ci.name} does not apply the local proof"
        applications := applications + 1
      if ci.name.getPrefix == `MathPapers.VonKochPrimeError.FromPrimes then
        unless ci.getUsedConstantsAsSet.contains `MathPapers.VonKochPrimeError.rh_from_prime_sums do
          throw <| IO.userError s!"{ci.name} does not apply the local proof"
        spectral := spectral + 1
      if let .thmInfo _ := ci then
        proofs := proofs.insert ci.name
        todo := ci.name :: todo
      else
        -- Lean generates a separate executable implementation of a recursive
        -- definition. Start at the checked definition. Reject any dependency
        -- on an executable implementation during the proof traversal below.
        if ci.isUnsafe || ci.isPartial then
          let some parent := Compiler.isUnsafeRecName? ci.name
            | throw <| IO.userError s!"Unexpected executable declaration {ci.name}"
          let some defn := env.toKernelEnv.find? parent
            | throw <| IO.userError s!"Missing logical definition {parent}"
          if defn.isUnsafe || defn.isPartial then
            throw <| IO.userError s!"Non-total logical definition {parent}"
          todo := parent :: todo
        else
          todo := ci.name :: todo
  for n in expected.toList do
    unless covered.contains n do throw <| IO.userError s!"Missing module {n}"
  unless applications == 20 do throw <| IO.userError s!"Found {applications} applications"
  unless spectral == 34 do throw <| IO.userError s!"Found {spectral} applications in FromPrimes"
  IO.println s!"{covered.size} modules with {proofs.size} theorems and {applications} + {spectral} RH applications"
  return todo

private def closure (env : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := [`MathPapers.VonKochPrimeError.rh_from_prime_sums]
  let mut remaining ← roots env
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let k := env.toKernelEnv
  repeat
    if todo.isEmpty then
      if remaining.isEmpty then break
      for n in [`MathPapers.VonKochPrimeError.pair_visible,
                `MathPapers.LindelofHypothesis.averaged_prime_test,
                `MathPapers.VonKochPrimeError.excess_at_rate,
                `MathPapers.LindelofHypothesis.averaged_gaussian_bound,
                `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.round_statement,
                `OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound,
                `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound] do
        unless seen.contains n do throw <| IO.userError s!"Missing dependency {n}"
      IO.println s!"Checked prime test and comparisons in RH proof ({seen.size} constants)"
      todo := remaining
      remaining := []
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    let some ci := k.find? n | throw <| IO.userError s!"Unknown constant {n}"
    for prefixName in [`PaperLib.RiemannZeta.re_eq_half_of_eq_zero,
                       `MathPapers.LindelofHypothesis.lindelof,
                       `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,
                       `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine] do
      if prefixName.isPrefixOf n then throw <| IO.userError s!"Forbidden dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    if let .axiomInfo _ := ci then
      unless permitted.contains n do throw <| IO.userError s!"Extra axiom {n}"
      axioms := axioms.insert n
    seen := seen.insert n ci
    if let .inductInfo val := ci then todo := val.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  for a in permitted do
    unless axioms.contains a do throw <| IO.userError s!"Missing expected axiom {a}"
  IO.println s!"{seen.size} constants with axioms {axioms.toList}"
  return seen

set_option maxHeartbeats 0 in
run_cmd do
  let decls ← closure (← getEnv)
  let ops := [`Quot.mk, `Quot.lift, `Quot.ind]
  let start ← mkEmptyEnvironment (trustLevel := 0)
  let verified ← start.toKernelEnv.replay (ops.foldl (fun m n => m.erase n) decls)
  for (n, original) in decls do
    let some result := verified.find? n | throwError "Missing after replay {n}"
    unless result.type == original.type do throwError "Type mismatch on {n}"
  logInfo m!"Replayed {decls.size} declarations from an empty kernel"

end PackageProofs
