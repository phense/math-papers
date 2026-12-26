import SignedAbelRemainder
import Lean

/-! Inspect the elaborated types and axiom dependencies of every exported logical
declaration. This includes private names and compiler-generated proofs. -/

open Lean

set_option pp.privateNames true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let types ← IO.FS.Handle.mk ".lake/signatures.txt" .write
  let axioms ← IO.FS.Handle.mk ".lake/axioms.tsv" .write
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  for s in ← IO.FS.lines ".lake/roots02b.txt" do
    let some n := Syntax.decodeNameLit ("`" ++ s) | throwError "Bad root {s}"
    if seen.contains n then throwError "Duplicate root {n}"
    let some ci := env.toKernelEnv.find? n | throwError "Missing declaration {n}"
    if ci.type.hasMVar || ci.type.hasFVar then throwError "Open type at {n}"
    let axs ← collectAxioms n
    for a in axs do
      unless allowed.contains a do throwError "Unexpected axiom {a} at {n}"
    let t ← Elab.Command.liftTermElabM (Meta.ppExpr ci.type)
    types.putStrLn s!"@{n} : {t}\n"
    axioms.putStrLn (String.intercalate "\t" (s :: axs.toList.map Name.toString))
    seen := seen.insert n
  types.flush
  axioms.flush
  IO.println s!"Inspected {seen.size} elaborated signatures and axiom sets"
