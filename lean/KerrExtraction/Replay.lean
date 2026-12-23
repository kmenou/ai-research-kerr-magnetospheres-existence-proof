import Lean
import Lean.Replay

/-!
Run with `lake env lean --run Replay.lean` after `lake build`.
No Kerr module is imported into this program. The program imports the project
as data and asks Lean's kernel to recheck it in a fresh environment containing
only its external dependencies. It also computes a transitive axiom inventory.
-/

open Lean

def required : Array Name := #[
  `Kerr.extraction_at, `Kerr.energy_extraction, `Kerr.stress_energy_extraction,
  `Kerr.extraction_from_regular_ends, `Kerr.Spin.currents, `Kerr.RegularEnds.signed,
  `Kerr.Slice.Regular.flux_derivative, `Kerr.RegularEnds.axis,
  `Kerr.Slice.Regular.log_deriv, `Kerr.signed_of_lines,
  `Kerr.qLine_deriv_extreme, `Kerr.RegularEnds.wall_extreme,
  `Kerr.extreme_corner_obstruction, `Kerr.extremal_log_law, `Kerr.extremal_no_mixed_derivative,
  `Kerr.Example.boundary_witness, `Kerr.Example.example_corner,
  `Kerr.EM.force_free_extraction, `Kerr.EM.Solution.representation,
  `Kerr.EM.Solution.poloidal_parallel, `Kerr.EM.Solution.rotation_parallel,
  `Kerr.EM.FieldData.lifted_diff, `Kerr.EM.Magnetosphere.pointwise,
  `Kerr.EM.Solution.local_energy, `Kerr.EM.Solution.local_torque, `Kerr.EM.Solution.cap_current,
  `Kerr.Spin.horizon_extraction_iff, `Kerr.Spin.outgoing_metric, `Kerr.Spin.shift_metric,
  `Kerr.EM.Magnetosphere.conservation, `Kerr.EM.Magnetosphere.dissipation,
  `Kerr.EndFlow.fixed_torque,
  `Kerr.EndFlow.at_half_speed,
  `Kerr.EM.Magnetosphere.peak,
  `Kerr.EndFlow.power_lower,
  `Kerr.EndFlow.square_bounds,
  `Kerr.EM.Magnetosphere.power_bounds,
  `Kerr.power_limit_bounds,
  `Kerr.EM.extinction_forces_concentration,
  `Kerr.Spin.light_formula,
  `Kerr.Spin.field_invariant,
  `Kerr.EM.Magnetosphere.magnetic_of_light,
  `Kerr.EM.Magnetosphere.two_lights,
  `Kerr.EM.FieldData.mixed,
  `Kerr.EM.Represented.closed,
  `Kerr.EM.Represented.force_identity,
  `Kerr.EM.solution_iff_stream,
  `Kerr.EM.Magnetosphere.light_conditions,
  `Kerr.EM.Solution.exceptional_rate,
  `Kerr.EM.Magnetosphere.no_radial_patch,
  `Kerr.EM.Magnetosphere.radial_variation,
  `Kerr.EM.Solution.radial_classification,
  `Kerr.Cone.Matches.current_vector,
  `Kerr.Cone.Matches.exact_iff,
  `Kerr.Cone.Matches.invariant,
  `Kerr.Cone.Matches.force_iff,
  `Kerr.Cone.Matches.bounded_iff,
  `Kerr.Cone.Example.as_loads,
  `Kerr.Cone.Example.solution,
  `Kerr.Cone.Example.timelike,
  `Kerr.Cone.Example.both_singular,
  `Kerr.Cone.Example.polar_singular,
  `Kerr.Cone.Example.bulk,
  `Kerr.Cone.Example.represented,
  `Kerr.Cone.Example.null_field_current,
  `Kerr.Cone.Example.one_end,
  `Kerr.Cone.Example.surface_eq,
  `Kerr.Cone.Example.opposite_powers,
  `Kerr.EM.Magnetosphere.infinity_angle,
  `Kerr.EM.Magnetosphere.extremal_angle,
  `Kerr.EM.Magnetosphere.corner,
  `Kerr.EM.Magnetosphere.corner_precise,
  `Kerr.EM.Magnetosphere.ingoing_axis,
  `Kerr.EM.Magnetosphere.outgoing_axis,
  `Kerr.EM.Magnetosphere.extremal_axis,
  `Kerr.EM.Magnetosphere.subextreme_axis,
  `Kerr.EM.Magnetosphere.polar_power,
  `Kerr.EM.Magnetosphere.small_cap,
  `Kerr.EM.Magnetosphere.infinity_flux,
  `Kerr.EM.Magnetosphere.extremal_flux,
  `Kerr.EM.Magnetosphere.concentration,
  `Kerr.EM.Magnetosphere.flux_growth,
  `Kerr.EM.Magnetosphere.order_obstruction,
  `Kerr.SignedBoundary.polar_current,
  `Kerr.SignedBoundary.polar_strict,
  `Kerr.SignedBoundary.polar_slopes,
  `Kerr.Slice.Regular.pole_order,
  `Kerr.Slice.Regular.slope_order,
  `Kerr.EM.Magnetosphere.no_order_box,
  `Kerr.EM.Magnetosphere.no_finite_box,
  `Kerr.EM.Magnetosphere.no_smooth_box,
  `Kerr.EM.Solution.polar_loads,
  `Kerr.EM.Magnetosphere.polar_field,
  `Kerr.EM.Magnetosphere.polar_toroidal,
  `Kerr.EM.Magnetosphere.no_smooth_corner,
  `Kerr.SignedBoundary.smooth_orders,
  `Kerr.EM.Magnetosphere.power_orders,
  `Kerr.EM.Magnetosphere.direct_log_law,
  `Kerr.EM.Magnetosphere.direct_log_finite,
  `Kerr.power_liminf,
  `Kerr.power_limit,
  `Kerr.strong_limit]

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `KerrExtraction}] {} 0
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut seen : Std.HashSet String := {}
  let mut thms := 0
  for m in src.header.modules, md in src.header.moduleData do
    if m.module.getRoot != `KerrExtraction then continue
    seen := seen.insert m.module.toString
    IO.println s!"{m.module}  {md.constants.size} entries"
    for i in md.imports do
      if i.module.getRoot != `KerrExtraction && !(external.any (·.module == i.module)) then
        external := external.push i
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsafe or partial declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom {ci.name}"
      if let some old := decls[ci.name]? then
        -- Parallel imports can generate identical equation lemmas.
        if let (.thmInfo a, .thmInfo b) := (old, ci) then
          if a == b then
            IO.println s!"Identical shared equation proof  {ci.name}"
            continue
        throw <| IO.userError s!"Conflicting repeated entry {ci.name}"
      if let .thmInfo _ := ci then thms := thms + 1
      decls := decls.insert ci.name ci
  if seen.isEmpty || decls.isEmpty then throw <| IO.userError "No declarations to check"
  let mut sources : Std.HashSet String := {}
  for file in (← (System.FilePath.mk "KerrExtraction").walkDir).push "KerrExtraction.lean" do
    if file.extension == some "lean" then
      let modName := String.intercalate "." (file.withExtension "").components
      unless seen.contains modName do throw <| IO.userError s!"Unimported file {file}"
      sources := sources.insert modName
  for name in seen do
    unless sources.contains name do throw <| IO.userError s!"No source file for {name}"
  for name in required do
    unless (decls[name]?).any (fun c => c matches .thmInfo _) do
      throw <| IO.userError s!"Missing required theorem {name}"
  IO.println s!"Required theorems present  {required.size}"
  let base ← importModules external {} 0
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"Duplicate in base environment {n}"
  let dst ← base.replay decls
  let mut state : CollectAxioms.State := {}
  for (n, _) in decls do
    if (dst.checked.get.find? n).isNone then throw <| IO.userError s!"Missing replay {n}"
    state := ((CollectAxioms.collect n |>.run dst).run state).2
  for a in state.axioms do
    unless allowed.contains a do throw <| IO.userError s!"Unapproved dependency {a}"
  IO.println s!"Modules checked  {seen.size} (exact source coverage)"
  IO.println s!"Kernel declarations  {decls.size} (includes generated declarations)"
  IO.println s!"Distinct theorem declarations  {thms} (includes generated proofs)"
  IO.println s!"Transitive axioms  {state.axioms}"
  IO.println "PASS    Lean kernel replay and axiom check"

