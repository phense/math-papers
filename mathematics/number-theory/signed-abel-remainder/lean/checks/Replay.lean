import Lean.Replay
import Lean

/-! Follow actual type and proof references before adding generated auxiliary roots.
Rebuild everything in a fresh kernel. Run after the inventory and root extraction. -/

open Lean

abbrev Graph := Std.HashMap Name ConstantInfo

def allowed := [`propext, `Classical.choice, `Quot.sound]
def arithmetic := `MathPapers.VonKochPrimeError.rh_from_prime_sums
def comparison := `MathPapers.LindelofHypothesis.averaged_prime_test
def applied := `MathPapers.SignedAbel.FromPrimes

def readNames (file : System.FilePath) : IO (List Name) := do
  let mut ns := []
  for s in ← IO.FS.lines file do
    let some n := Syntax.decodeNameLit ("`" ++ s) | throw <| IO.userError s!"Invalid name {s}"
    ns := n :: ns
  if ns.isEmpty then throw <| IO.userError s!"Empty declaration list {file}"
  return ns

def traceProofs (env : Environment) (seeds : List Name) (previous : Graph)
    (conditional : Bool) : IO Graph := do
  let k := env.toKernelEnv
  let mut seen := previous
  let mut todo := seeds
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    let some ci := k.find? n | throw <| IO.userError s!"Missing constant {n}"
    if conditional && ([arithmetic, comparison, applied, `OAI].any (·.isPrefixOf n)) then
      throw <| IO.userError s!"Arithmetic dependency in conditional proof {n}"
    if [`PaperLib.RiemannZeta.re_eq_half_of_eq_zero,
        `MathPapers.LindelofHypothesis.lindelof, `MathPapers.SignedAbel.PillarComparison,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,
        `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine,
        `sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat].any (·.isPrefixOf n) then
      throw <| IO.userError s!"Forbidden dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throw <| IO.userError s!"Nonstandard axiom {n}"
    seen := seen.insert n ci
    if let .inductInfo val := ci then todo := val.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  return seen

/-- Each row gives the selected result and one reachable package declaration.
An external module cannot depend on the importing package. -/
def localPaths (env : Environment) (roots results : List Name) : IO Unit := do
  let allRoots := roots.foldl (fun (s : NameSet) n => s.insert n) {}
  let out ← IO.FS.Handle.mk ".lake/paths02b.tsv" .write
  let edges ← IO.FS.Handle.mk ".lake/edges02b.tsv" .write
  let k := env.toKernelEnv
  for n in roots do
    let some ci := k.find? n | throw <| IO.userError s!"Missing local root {n}"
    for d in ci.getUsedConstantsAsSet do
      if allRoots.contains d then edges.putStrLn s!"{n}\t{d}"
  for result in results do
    let some ci := k.find? result | throw <| IO.userError s!"Missing result {result}"
    unless ci.isTheorem do throw <| IO.userError s!"Result is not a theorem {result}"
    unless allRoots.contains result do throw <| IO.userError s!"Result not exported {result}"
    let mut todo := [result]
    let mut seen : NameSet := {}
    let mut usesPrime := false
    repeat
      let n :: tail := todo | break
      todo := tail
      if seen.contains n then continue
      seen := seen.insert n
      out.putStrLn s!"{result}\t{n}"
      let some info := k.find? n | throw <| IO.userError s!"Unknown local constant {n}"
      for d in info.getUsedConstantsAsSet do
        if d == arithmetic then usesPrime := true
        if allRoots.contains d then todo := d :: todo
    unless usesPrime == applied.isPrefixOf result do
      throw <| IO.userError s!"Wrong prime-test dependency {result}"
  out.flush
  edges.flush

def checkScope (env : Environment) (results source : List Name) (seen : Graph) : IO Unit := do
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`SignedAbelRemainder).isPrefixOf m then
      modules := modules + 1
      unless m == `SignedAbelRemainder || m == `SignedAbelRemainder.Core ||
          data.constants.any (fun ci => seen.contains ci.name) do
        throw <| IO.userError s!"Module outside the selected results {m}"
  let missing := source.filter fun n => !seen.contains n
  unless missing.isEmpty do throw <| IO.userError s!"Outside result proofs {missing}"
  for n in results do
    unless source.contains n do throw <| IO.userError s!"Untracked result {n}"
  IO.println s!"{results.length} results, {source.length} source declarations, {modules} modules"

/-- Record every direct edge of the traced proof graph, including mutual
inductive dependencies. Edge targets index the rows from zero. -/
def writeGraph (seen : Graph) : IO Unit := do
  let rows := seen.toList
  let mut idx : Std.HashMap Name Nat := {}
  for (n, _) in rows, i in [0:rows.length] do idx := idx.insert n i
  let out ← IO.FS.Handle.mk ".lake/graph02b.jsonl" .write
  for (n, ci) in rows do
    let mut ds := ci.getUsedConstantsAsSet
    if let .inductInfo val := ci then
      for sibling in val.all do
        if n != sibling then ds := ds.insert sibling
    let mut edges := #[]
    for d in ds do
      let some i := idx[d]? | throw <| IO.userError s!"Untracked edge {n} to {d}"
      edges := edges.push i
    out.putStrLn (toJson (n.toString, edges)).compress
  out.flush

/-- String and numeric components must remain distinct when comparing Lean
names to the exporter's indices. -/
def nameArray (n : Name) : Json := Id.run do
  let mut parts := []
  let mut curr := n
  repeat
    match curr with
    | .anonymous => break
    | .str p s => parts := toJson s :: parts; curr := p
    | .num p i => parts := toJson i :: parts; curr := p
  return .arr parts.toArray

def auditKernel (initial replayed : Kernel.Environment) (seen : Graph) : IO Unit := do
  let out ← IO.FS.Handle.mk ".lake/kernel02b.jsonl" .write
  let mut generated := 0
  let checked := replayed.constants.toList
  for (n, ci) in checked do
    let some original := initial.find? n | throw <| IO.userError s!"Unknown replay output {n}"
    unless ci.type == original.type do throw <| IO.userError s!"Type mismatch on {n}"
    if !seen.contains n then
      let .recInfo a := ci | throw <| IO.userError s!"Unexpected generated constant {n}"
      let .recInfo b := original | throw <| IO.userError s!"Expected recursor {n}"
      unless a == b do throw <| IO.userError s!"Changed recursor {n}"
      generated := generated + 1
    out.putStrLn (nameArray n).compress
  out.flush
  unless checked.length == seen.size + generated do
    throw <| IO.userError "Incomplete kernel replay"
  IO.println s!"Kernel contains {checked.length} names including {generated} additional recursors"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SignedAbelRemainder }] {}
  let roots ← readNames ".lake/roots02b.txt"
  let results ← readNames ".lake/results02b.txt"
  let source ← readNames ".lake/source02b.txt"
  localPaths env roots results
  let core ← traceProofs env (results.filter fun n => !applied.isPrefixOf n) {} true
  for n in [`MathPapers.VonKochPrimeError.defect_eq, `MathPapers.VonKochPrimeError.right_defect,
            `MathPapers.VonKochPrimeError.Single.primitive_wave,
            `MathPapers.VonKochPrimeError.Single.zero_square_mass,
            `PaperLib.LSeries.chebyshev_psi1_explicit_formula] do
    unless core.contains n do throw <| IO.userError s!"Missing analytic input {n}"
  IO.println s!"Conditional result closure contains {core.size} constants"
  let full ← traceProofs env results core false
  for n in [arithmetic,comparison] do
    unless full.contains n do throw <| IO.userError s!"Missing arithmetic input {n}"
  checkScope env results source full
  IO.println s!"Result closure contains {full.size} constants"
  if args == ["scope"] then return
  unless args.isEmpty do throw <| IO.userError "Unexpected argument"
  let seen ← traceProofs env roots full false
  for a in allowed do
    unless seen.contains a do throw <| IO.userError s!"Missing expected axiom {a}"
  IO.println s!"{roots.length} logical roots and {seen.size} constants with axioms {allowed}"
  writeGraph seen
  -- The kernel generates these three declarations when replaying Quot.
  let ops := [`Quot.mk, `Quot.lift, `Quot.ind]
  let start ← mkEmptyEnvironment (trustLevel := 0)
  let verified ← start.toKernelEnv.replay (ops.foldl (fun m n => m.erase n) seen)
  for (n, original) in seen do
    let some result := verified.find? n | throw <| IO.userError s!"Missing after replay {n}"
    unless result.type == original.type do throw <| IO.userError s!"Type mismatch on {n}"
  auditKernel env.toKernelEnv verified seen
  IO.println s!"Replayed {seen.size} declarations from an empty kernel"
