-- SPDX-License-Identifier: CC-BY-4.0
import FareyFourthMoment
import PaperLib.Meta.Megatheorem
import Lean.Replay
import Lean

/-!
Replay the combined dependency closure of the audited theorems from a
trust-zero environment. Run after the default Lake build. The roots match the thirteen groups of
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
  `FareyFourthMoment.SecondMoment.fareyContL2_isBigO_of_rh,
  `FareyFourthMoment.rotation_transfer,
  `FareyFourthMoment.control_of_rh,
  `FareyFourthMoment.Control.tail,
  `FareyFourthMoment.Control.transfer,
  `FareyFourthMoment.reflection,
  `FareyFourthMoment.Control.minor,
  `FareyFourthMoment.minor_sup_of_rh,
  `FareyFourthMoment.minor_integral_of_rh,
  `FareyFourthMoment.count_by_numerator,
  `FareyFourthMoment.row_error,
  `FareyFourthMoment.profile_count_error,
  `FareyFourthMoment.continuous_F,
  `FareyFourthMoment.zero_arc,
  `FareyFourthMoment.profile_limit,
  `FareyFourthMoment.Control.profile_decay,
  `FareyFourthMoment.profile_integrable_of_rh,
  `FareyFourthMoment.Control.profile_tail,
  `FareyFourthMoment.profile_pos_of_rh,
  `FareyFourthMoment.Control.profile_integral_limit,
  `FareyFourthMoment.rest_away,
  `FareyFourthMoment.cells_disjoint,
  `FareyFourthMoment.Control.major_point,
  `FareyFourthMoment.volume_arcs_le,
  `FareyFourthMoment.Localization.error_integrable,
  `FareyFourthMoment.Control.joint_error,
  `FareyFourthMoment.joint_error_of_rh,
  `FareyFourthMoment.Localization.test_error,
  `FareyFourthMoment.Localization.frozen_eq,
  `FareyFourthMoment.Localization.anchor_error_limit,
  `FareyFourthMoment.pair_interior,
  `FareyFourthMoment.atom_summable,
  `FareyFourthMoment.paired_limit_of_rh,
  `FareyFourthMoment.interval_limit_of_rh,
  `FareyFourthMoment.circle_limit_of_rh,
  `FareyFourthMoment.periodic_limit_of_rh,
  `FareyFourthMoment.omitted_mass_of_rh,
  `FareyFourthMoment.finite_list_strict_of_rh,
  `FareyFourthMoment.tail_le,
  `FareyFourthMoment.atom_tail_le,
  `FareyFourthMoment.weight_zeta,
  `FareyFourthMoment.total_pos_of_rh,
  `FareyFourthMoment.total_limit_of_rh,
  `FareyFourthMoment.source_integral,
  `FareyFourthMoment.block_mass,
  `FareyFourthMoment.peaks_integral,
  `FareyFourthMoment.weak_interval_of_rh,
  `FareyFourthMoment.weak_circle_of_rh,
  `FareyFourthMoment.Localization.selection_bound,
  `FareyFourthMoment.selection_limit_of_rh,
  `FareyFourthMoment.half_limit_of_rh,
  `FareyFourthMoment.family_limit_of_rh,
  `FareyFourthMoment.missed_limit_of_rh,
  `FareyFourthMoment.missed_cutoff_of_rh,
  `FareyFourthMoment.power_tail,
  `FareyFourthMoment.Dyadic.median_bound,
  `FareyFourthMoment.Dyadic.sum_fourth,
  `FareyFourthMoment.Dyadic.gcd_sum,
  `FareyFourthMoment.Dyadic.signal_L2,
  `FareyFourthMoment.cancellation_of_power,
  `FareyFourthMoment.cancellation_of_rh,
  `FareyFourthMoment.Envelope.power_bound,
  `FareyFourthMoment.Envelope.bands_fourth,
  `FareyFourthMoment.Envelope.remainder_fourth,
  `FareyFourthMoment.Envelope.global_bound,
  `FareyFourthMoment.Envelope.rest_limit,
  `FareyFourthMoment.Envelope.rest_test,
  `FareyFourthMoment.profile_integrable_of_cancellation,
  `FareyFourthMoment.Quarter.major_point,
  `FareyFourthMoment.Envelope.localization,
  `FareyFourthMoment.profile_pos_of_cancellation,
  `FareyFourthMoment.joint_error_of_cancellation,
  `FareyFourthMoment.selection_limit_of_cancellation,
  `FareyFourthMoment.missed_cutoff_of_cancellation,
  `FareyFourthMoment.paired_limit_of_cancellation,
  `FareyFourthMoment.interval_limit_of_cancellation,
  `FareyFourthMoment.circle_limit_of_cancellation,
  `FareyFourthMoment.weak_interval_of_cancellation,
  `FareyFourthMoment.weak_circle_of_cancellation,
  `FareyFourthMoment.total_limit_of_cancellation,
  `FareyFourthMoment.SecondMoment.integral_fareyDiscrepancy_mul_exp,
  `FareyFourthMoment.SecondMoment.abs_mertens_le_two_pi_mul_fareyContL1,
  `FareyFourthMoment.first_bound,
  `FareyFourthMoment.quarter_of_bounded,
  `FareyFourthMoment.profile_integrable_of_bounded,
  `FareyFourthMoment.localization_of_bounded,
  `FareyFourthMoment.defect_of_bounded,
  `FareyFourthMoment.lower_of_bounded,
  `FareyFourthMoment.Upper.profile,
  `FareyFourthMoment.Upper.rest_limit,
  `FareyFourthMoment.upper_iff_total,
  `FareyFourthMoment.upper_iff_interval,
  `FareyFourthMoment.upper_iff_circle,
  `FareyFourthMoment.Upper.first_limit,
  `FareyFourthMoment.mertens_limit_of_total,
  `FareyFourthMoment.fourth_jump_formula,
  `FareyFourthMoment.rescaled_cell,
  `FareyFourthMoment.Localization.rescaled_error,
  `FareyFourthMoment.Localization.relative_error,
  `FareyFourthMoment.moving_half_of_bounded,
  `FareyFourthMoment.moving_half_of_rh,
  `FareyFourthMoment.cosine_sum,
  `FareyFourthMoment.cosine_zeta,
  `FareyFourthMoment.cosine_ratio,
  `FareyFourthMoment.spatialTest_sum,
  `FareyFourthMoment.Upper.spatial_limit,
  `FareyFourthMoment.Upper.spatial_ratio,
  `FareyFourthMoment.spatial_ratio_of_rh,
  `FareyFourthMoment.profile_error,
  `FareyFourthMoment.rational_profile_right,
  `FareyFourthMoment.rational_profile_left,
  `FareyFourthMoment.profile_cut,
  `FareyFourthMoment.Fast.profile_decay,
  `FareyFourthMoment.profile_and_tail_of_rh,
  `FareyFourthMoment.relative_rate_of_rh,
  `FareyFourthMoment.double_zero,
  `FareyFourthMoment.fine_cut_transfer,
  `FareyFourthMoment.fast_of_rh,
  `FareyFourthMoment.Fast.transfer,
  `FareyFourthMoment.Fast.short_cut,
  `FareyFourthMoment.Fast.long_cut,
  `FareyFourthMoment.Fast.square_transfer,
  `FareyFourthMoment.Frame.cells_disjoint,
  `FareyFourthMoment.Frame.integral_cell,
  `FareyFourthMoment.Fast.outside_square,
  `FareyFourthMoment.Fast.double_square,
  `FareyFourthMoment.Fast.double_test,
  `FareyFourthMoment.Fast.paired_orders,
  `FareyFourthMoment.energy_of_rh,
  `FareyFourthMoment.difference_of_rh,
  `FareyFourthMoment.dyadic_rate,
  `FareyFourthMoment.weak_rate_of_rh,
  `FareyFourthMoment.circle_rate_of_rh,
  `FareyFourthMoment.total_rate_of_rh,
  `FareyFourthMoment.power_tail_upto,
  `FareyFourthMoment.rational_increments,
  `FareyFourthMoment.U_increment,
  `FareyFourthMoment.secondSaw_step,
  `FareyFourthMoment.weighted_rotation,
  `FareyFourthMoment.weighted_cut,
  `FareyFourthMoment.RangeBound.center_height,
  `FareyFourthMoment.RangeBound.weighted,
  `FareyFourthMoment.Frame.disjoint_upto,
  `FareyFourthMoment.RangeBound.outer_height,
  `FareyFourthMoment.RangeBound.sum_mates,
  `FareyFourthMoment.RangeBound.offsets,
  `FareyFourthMoment.RangeBound.increment,
  `FareyFourthMoment.RangeBound.deviation,
  `FareyFourthMoment.RangeBound.cross,
  `FareyFourthMoment.RangeBound.sum_squares,
  `FareyFourthMoment.RangeBound.spread,
  `FareyFourthMoment.RangeBound.test_weight,
  `FareyFourthMoment.double_base_square,
  `FareyFourthMoment.RangeBound.fourth_pair,
  `FareyFourthMoment.paired_test,
  `FareyFourthMoment.both_difference,
  `FareyFourthMoment.rectangles_difference,
  `FareyFourthMoment.RangeBound.exterior_cost,
  `FareyFourthMoment.paired_difference,
  `FareyFourthMoment.scale_of_rh,
  `FareyFourthMoment.paired_difference_of_rh,
  `FareyFourthMoment.paired_rate_of_rh,
  `FareyFourthMoment.paired_circle_rate_of_rh,
  `FareyFourthMoment.paired_total_rate_of_rh,
  `FareyFourthMoment.spread_integrable,
  `FareyFourthMoment.Wide.spread_cell,
  `FareyFourthMoment.spread_off,
  `FareyFourthMoment.Frame.spread_term,
  `FareyFourthMoment.Frame.spread_mass,
  `FareyFourthMoment.Frame.spread_deficit,
  `FareyFourthMoment.Frame.spread_le,
  `FareyFourthMoment.Fast.profile_bound,
  `FareyFourthMoment.Fast.profile_square,
  `FareyFourthMoment.Fast.excess,
  `FareyFourthMoment.variation_nonneg,
  `FareyFourthMoment.Fast.variation,
  `FareyFourthMoment.spread_test,
  `FareyFourthMoment.variation_of_rh,
  `FareyFourthMoment.measurable_rate_of_rh,
  `FareyFourthMoment.integral_tail_of_rh,
  `FareyFourthMoment.refined_relative_of_rh,
  `FareyFourthMoment.Prefix.Bound.increasing,
  `FareyFourthMoment.Prefix.cross_integral,
  `FareyFourthMoment.Prefix.Bound.row_le,
  `FareyFourthMoment.Prefix.Bound.cauchy_sum,
  `FareyFourthMoment.Prefix.Bound.cauchy_mean,
  `FareyFourthMoment.Prefix.Bound.mean_interval,
  `FareyFourthMoment.Prefix.Bound.cost_le,
  `FareyFourthMoment.Prefix.dilation_sum,
  `FareyFourthMoment.Prefix.dilation_series,
  `FareyFourthMoment.Prefix.Box.integrand_diff,
  `FareyFourthMoment.Prefix.perron,
  `FareyFourthMoment.Prefix.Box.shift,
  `FareyFourthMoment.Prefix.Box.contour,
  `FareyFourthMoment.Prefix.Box.reciprocal_uniform,
  `FareyFourthMoment.Prefix.powers_le,
  `FareyFourthMoment.Prefix.estimate_of_rh,
  `FareyFourthMoment.Prefix.centered_sum,
  `FareyFourthMoment.Prefix.centered_bound,
  `FareyFourthMoment.Prefix.near_bound,
  `FareyFourthMoment.Prefix.Transform.center,
  `FareyFourthMoment.Prefix.center_of_rh,
  `FareyFourthMoment.Prefix.displacement,
  `FareyFourthMoment.Prefix.Transform.fit,
  `FareyFourthMoment.Prefix.Transform.near_zero,
  `FareyFourthMoment.root_profile_of_rh,
  `FareyFourthMoment.Prefix.Transform.square,
  `FareyFourthMoment.Prefix.Transform.window,
  `FareyFourthMoment.Prefix.Transform.outside,
  `FareyFourthMoment.excess_fourth,
  `FareyFourthMoment.Prefix.Transform.excess,
  `FareyFourthMoment.variation_of_excess,
  `FareyFourthMoment.root_variation_of_rh,
  `FareyFourthMoment.Canonical.minor_sup,
  `FareyFourthMoment.Canonical.minor_integral,
  `FareyFourthMoment.Canonical.rest_limit,
  `FareyFourthMoment.Canonical.profile_integrable,
  `FareyFourthMoment.Canonical.profile_pos,
  `FareyFourthMoment.Canonical.joint_error,
  `FareyFourthMoment.Canonical.paired_limit,
  `FareyFourthMoment.Canonical.interval_limit,
  `FareyFourthMoment.Canonical.circle_limit,
  `FareyFourthMoment.Canonical.periodic_limit,
  `FareyFourthMoment.Canonical.weak_interval,
  `FareyFourthMoment.Canonical.weak_circle,
  `FareyFourthMoment.Canonical.total_pos,
  `FareyFourthMoment.Canonical.total_limit,
  `FareyFourthMoment.Canonical.omitted_mass,
  `FareyFourthMoment.Canonical.finite_list_strict,
  `FareyFourthMoment.Canonical.selection_limit,
  `FareyFourthMoment.Canonical.half_limit,
  `FareyFourthMoment.Canonical.moving_half,
  `FareyFourthMoment.Canonical.family_limit,
  `FareyFourthMoment.Canonical.missed_limit,
  `FareyFourthMoment.Canonical.missed_cutoff,
  `FareyFourthMoment.Canonical.spatial_ratio,
  `FareyFourthMoment.Canonical.weak_rate,
  `FareyFourthMoment.Canonical.circle_rate,
  `FareyFourthMoment.Canonical.total_rate,
  `FareyFourthMoment.Canonical.profile_and_tail,
  `FareyFourthMoment.Canonical.relative_rate,
  `FareyFourthMoment.Canonical.variation,
  `FareyFourthMoment.Canonical.measurable_rate,
  `FareyFourthMoment.Canonical.integral_tail,
  `FareyFourthMoment.Canonical.refined_relative,
  `FareyFourthMoment.Canonical.prefix_estimate,
  `FareyFourthMoment.Canonical.rational_center,
  `FareyFourthMoment.Canonical.root_profile,
  `FareyFourthMoment.Canonical.root_variation]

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
  let canonical := (`FareyFourthMoment.Canonical).isPrefixOf root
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
  m.getRoot == `FareyFourthMoment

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
  let nCanon := roots.countP ((`FareyFourthMoment.Canonical).isPrefixOf ·)
  IO.println s!"Axioms checked for {roots.length-nCanon} standard and {nCanon} canonical roots."
  replay used
  let mods := env.header.moduleNames.filter projectModule |>.qsort Name.lt
  IO.println s!"Verified {roots.length} theorems across {mods.size} local modules."
  IO.FS.withFile ".lake/FareyModules.tsv" .write fun out => do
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
