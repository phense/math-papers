import Lean.Replay
import Lean
import LindelofHypothesis.LindelofProof

/-!
Test the precise statement and replay its proof from an empty kernel
environment. The traversal uses the type and body of each declaration,
including opaque constants. It does not consult the imported axiom cache.
Run with `lake env lean checks/IndependentProof.lean` after the build.
-/

open Lean MathPapers.LindelofHypothesis

example : ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => riemannZeta ((1 : ℂ) / 2 + (t : ℂ) * Complex.I))
      (fun t : ℝ => t ^ ε) := lindelof

#print axioms lindelof

namespace IndependentProof

private def forbidden : List Name :=
  [`RiemannHypothesis, `GeneralizedRiemannHypothesis,
   `PaperLib.RiemannZeta.re_eq_half_of_eq_zero,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.selects,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.critical_line_of_comparison,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis]

private def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

private def required : List Name :=
  [``riemannZeta, ``Asymptotics.IsBigO, ``Complex.I, ``_root_.LindelofHypothesis,
   ``lindelof, ``horizontal_of_zero_free, ``visible_zero, ``lh_of_averaged_prime_test,
   ``rational_prime_analytic, ``boosted_blocks, ``averaged_prime_test,
   ``rational_no_excess, ``rationalDigits,
   ``primeSample_average, ``averaged_gaussian_bound] ++
  -- Follow the estimates inside the cited theorems, including private
  -- lemmas in the pinned sources. Importing their modules is insufficient.
  let oai := `OAI.NumberTheory.ExtendedRiemannHypothesis
  let internal := fun file name => mkPrivateNameCore (oai ++ file) (oai ++ name)
  [oai ++ `Primes.chebotarev,
   oai ++ `Primes.Gaussian.explicit,
   oai ++ `Primes.Selection.dominant_windows,
   oai ++ `Primes.Selection.pack,
   -- Lemma 6, including the two losses in (3a).
   oai ++ `Primes.round_statement,
   internal `Primes.Round.Numerics `Primes.Round.fit,
   oai ++ `Primes.Round.Mesh.sample,
   internal `Primes.Round.Proof `Primes.Round.roundScale,
   -- The three costs in the proof of (4).
   oai ++ `arithmeticBound,
   oai ++ `Activation.LowSensors.law,
   oai ++ `Activation.High.law,
   oai ++ `Activation.Extraction.law,
   internal `Activation.Theorem `Activation.estimate,
   -- Digit increments and the final read and carry costs in (5a).
   oai ++ `gainLowerBound,
   oai ++ `DigitSum.Attainable.step,
   internal `DigitSum.Successor `DigitSum.on_schedule,
   internal `DigitSum.Carry `DigitSum.gain_bound,
   internal `DigitSum.Carry `DigitSum.eventually_margin]

private def closure (env : Environment) (root : Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := [root]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  let k := env.toKernelEnv
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    let some ci := k.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Non-total declaration {n}"
    if forbidden.any (·.isPrefixOf n) then throw <| IO.userError s!"Forbidden dependency {n}"
    if let .axiomInfo _ := ci then
      unless permitted.contains n do throw <| IO.userError s!"Additional axiom {n}"
      axioms := axioms.insert n
    if let some i := env.getModuleIdxFor? n then
      modules := modules.insert env.header.moduleNames[i.toNat]!
    seen := seen.insert n ci
    if let .inductInfo val := ci then todo := val.all ++ todo
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in permitted do
    unless axioms.contains n do throw <| IO.userError s!"Missing expected axiom {n}"
  IO.println s!"{seen.size} constants from {modules.size} modules. Axioms {axioms.toList}"
  for prefixName in [`OAI,`LindelofHypothesis,`PaperLib] do
    let ms := modules.toList.filter (prefixName.isPrefixOf ·)
    IO.println s!"{ms.length} modules under {prefixName}"
    if prefixName == `PaperLib then
      for m in ms do IO.println s!"Used {m}"
  -- Check each named local declaration, excluding generated nested declarations.
  let mut count := 0
  for m in env.header.moduleNames, modData in env.header.moduleData do
    if !(`LindelofHypothesis).isPrefixOf m then continue
    for ci in modData.constants do
      if ci.name.getPrefix != `MathPapers.LindelofHypothesis then continue
      unless seen.contains ci.name do throw <| IO.userError s!"Unused declaration {ci.name}"
      count := count + 1
  IO.println s!"{count} named local declarations in the proof"
  return seen

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := ``lindelof
  let cs ← closure env root
  -- Adding Quot generates its three operations. Compare their types afterwards.
  let operations := [`Quot.mk, `Quot.lift, `Quot.ind]
  let input := operations.foldl (fun m n => m.erase n) cs
  let start ← mkEmptyEnvironment (trustLevel := 0)
  let verified ← start.toKernelEnv.replay input
  for (n, original) in cs do
    let some result := verified.find? n | throwError "No replayed declaration {n}"
    unless result.type == original.type do throwError "Type mismatch on {n}"
  logInfo m!"Replayed {root} from an empty kernel environment"

end IndependentProof
