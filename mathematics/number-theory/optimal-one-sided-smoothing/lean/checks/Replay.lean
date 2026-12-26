import Lean.Replay
import Lean

open Lean

/-- The main theorem and intermediate results stated separately in Sections 2–12. -/
def manuscript : List Name :=
  [`MathPapers.OneSidedSmoothing.optimal_smoothing,
    `MathPapers.OneSidedSmoothing.Window.corrected_majorant,
    `MathPapers.OneSidedSmoothing.Window.rest_minorant,
    `MathPapers.OneSidedSmoothing.Window.price_range,
    `MathPapers.OneSidedSmoothing.action_le,
    `MathPapers.OneSidedSmoothing.action_convex,
    `MathPapers.OneSidedSmoothing.Best.profile_bounds,
    `MathPapers.OneSidedSmoothing.Best.unique,
    `MathPapers.OneSidedSmoothing.Best.profile_left,
    `MathPapers.OneSidedSmoothing.Best.stability,
    `MathPapers.OneSidedSmoothing.Response.kolmogorov,
    `MathPapers.OneSidedSmoothing.Entire.profile_entire,
    `MathPapers.OneSidedSmoothing.Entire.optimal_density,
    `MathPapers.OneSidedSmoothing.exact_series,
    `MathPapers.OneSidedSmoothing.Histogram.exact_rational_series,
    `MathPapers.OneSidedSmoothing.Histogram.rational_characterization,
    `MathPapers.OneSidedSmoothing.Histogram.rationalTrial_estimate,
    `MathPapers.OneSidedSmoothing.Histogram.certified_interval,
    `MathPapers.OneSidedSmoothing.Prime.shapeConstant_eq,
    `MathPapers.OneSidedSmoothing.Response.form_upper,
    `MathPapers.OneSidedSmoothing.Response.form_lower,
    `MathPapers.OneSidedSmoothing.Response.solve_response,
    `MathPapers.OneSidedSmoothing.Response.coefficient_pos,
    `MathPapers.OneSidedSmoothing.Response.exact_gain,
    `MathPapers.OneSidedSmoothing.Response.model_correction,
    `MathPapers.OneSidedSmoothing.Response.prime_correction,
    `MathPapers.OneSidedSmoothing.Response.psi_correction,
    `MathPapers.OneSidedSmoothing.FromPaper02.exact_second_cost,
    `MathPapers.OneSidedSmoothing.FromPaper02.exact_second_bounds]

/-- Check the proof dependency graph before adding generated auxiliary declarations. -/
def checkScope (env : Environment) (seen : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut modules := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`OneSidedSmoothing).isPrefixOf m then
      modules := modules + 1
      unless m == `OneSidedSmoothing.Core || data.constants.any (fun ci => seen.contains ci.name) do
        throw <| IO.userError s!"Module outside manuscript proofs: {m}"
  let mut audited : NameSet := {}
  for line in ← IO.FS.lines ".lake/source02a.txt" do
    let some n := Syntax.decodeNameLit ("`" ++ line)
      | throw <| IO.userError s!"Invalid source name: {line}"
    unless seen.contains n do throw <| IO.userError s!"Outside manuscript proofs: {n}"
    audited := audited.insert n
  for n in manuscript do
    unless audited.contains n do throw <| IO.userError s!"Missing manuscript audit: {n}"
  IO.println s!"{manuscript.length} manuscript results, {audited.size} source declarations, {modules} modules"
  IO.println s!"Manuscript closure contains {seen.size} constants"

def runProofs (root : Name) (names : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let mut todo : List Name := []
  for s in (← IO.FS.lines names) do
    let some n := Syntax.decodeNameLit ("`" ++ s)
      | throw <| IO.userError s!"Invalid name {s}"
    todo := n :: todo
  if todo.isEmpty then throw <| IO.userError "No roots"
  IO.println s!"{todo.length} proof and definition roots"
  let mut remaining := todo
  let mut mainOnly := true
  todo := [`MathPapers.OneSidedSmoothing.optimal_smoothing]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let k := env.toKernelEnv
  repeat
    if todo.isEmpty then
      if remaining.isEmpty then break
      if mainOnly then
        for n in [`MathPapers.VonKochPrimeError.rh_from_prime_sums,
                  `MathPapers.VonKochPrimeError.Single.power_residual,
                  `MathPapers.VonKochPrimeError.signed_transfer,
                  `MathPapers.LindelofHypothesis.averaged_prime_test,
                  `MathPapers.OneSidedSmoothing.Entire.optimal_density,
                  `MathPapers.OneSidedSmoothing.Histogram.exact_rational_series,
                  `MathPapers.OneSidedSmoothing.Histogram.certified_interval,
                  `MathPapers.OneSidedSmoothing.Response.prime_correction] do
          unless seen.contains n do throw <| IO.userError s!"Missing main dependency {n}"
        IO.println s!"Main theorem closure contains {seen.size} constants"
        mainOnly := false
        todo := manuscript
        continue
      checkScope env seen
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

  let ops := [`Quot.mk, `Quot.lift, `Quot.ind]
  let start ← mkEmptyEnvironment (trustLevel := 0)
  let verified ← start.toKernelEnv.replay (ops.foldl (fun m n => m.erase n) seen)
  for (n, original) in seen do
    let some result := verified.find? n | throw <| IO.userError s!"Missing after replay {n}"
    unless result.type == original.type do throw <| IO.userError s!"Type mismatch on {n}"
  IO.println s!"Replayed {seen.size} declarations from an empty kernel"

def main (args : List String) : IO Unit := do
  let [root, names] := args | throw <| IO.userError "Expected module and list of roots"
  runProofs root.toName names
