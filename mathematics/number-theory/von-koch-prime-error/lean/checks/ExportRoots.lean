import Lean

/-!
Select every logical declaration in the package for leanexport.
Include private lemmas and generated proofs, even those unreachable
from the public statements listed in Audit.lean. Run this file with
lean --run after building the package. Only names go to stdout.
-/

open Lean

def main (args : List String) : IO Unit := do
  let root ← match args with
    | [] => pure `VonKochPrimeError
    | [name] => pure name.toName
    | _ => throw <| IO.userError "Expected at most one package root module"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let mut expected : NameSet := {}
  expected := expected.insert root
  for p in ← (System.FilePath.mk root.toString).walkDir do
    if p.extension == some "lean" then
      expected := expected.insert (← moduleNameOfFileName p none)
  let mut covered : NameSet := {}
  let mut roots : NameSet := {}
  let mut thms : NameSet := {}
  for m in env.header.moduleNames, modData in env.header.moduleData do
    unless root.isPrefixOf m do continue
    unless expected.contains m do throw <| IO.userError s!"No source for {m}"
    covered := covered.insert m
    for ci in modData.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
      if let .thmInfo _ := ci then thms := thms.insert ci.name
      if ci.isUnsafe || ci.isPartial then
        let some parent := Compiler.isUnsafeRecName? ci.name
          | throw <| IO.userError s!"Unexpected executable declaration {ci.name}"
        let some original := env.toKernelEnv.find? parent
          | throw <| IO.userError s!"No checked definition for {parent}"
        if original.isUnsafe || original.isPartial then
          throw <| IO.userError s!"Non-total definition {parent}"
        roots := roots.insert parent
      else
        roots := roots.insert ci.name
  for m in expected.toList do
    unless covered.contains m do throw <| IO.userError s!"Missing module {m}"
  for n in thms.toList do
    unless roots.contains n do throw <| IO.userError s!"Missing theorem {n}"
  if thms.size == 0 then throw <| IO.userError "No theorems to export"
  for n in roots.toList do
    let s := n.toString
    unless Syntax.decodeNameLit ("`" ++ s) == some n do
      throw <| IO.userError s!"Name cannot round-trip through leanexport: {s}"
    IO.println s
  IO.eprintln s!"{covered.size} modules, {roots.size} logical roots, {thms.size} theorem declarations"
