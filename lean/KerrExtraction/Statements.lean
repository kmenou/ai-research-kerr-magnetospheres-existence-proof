import KerrExtraction

/-!
Main statements and selected independent #print axioms queries.
Replay.lean checks transitive axioms over the entire local library.
Invoke with `lake env lean Statements.lean`.
-/

open Kerr

#print Kerr.SignedAt
#print Kerr.SignedBoundary
#print Kerr.Slice.Regular
#print Kerr.RayEnd
#print Kerr.RegularEnds
#check @Kerr.extraction_at
#check @Kerr.energy_extraction
#check @Kerr.Spin.currents
#check @Kerr.stress_energy_extraction
#check @Kerr.extraction_from_regular_ends
#check @Kerr.Slice.Regular.flux_derivative
#check @Kerr.RegularEnds.axis

#check @Kerr.qLine_deriv_extreme
#check @Kerr.RegularEnds.wall_extreme
#check @Kerr.extreme_corner_obstruction
#check @Kerr.extremal_log_law
#check @Kerr.extremal_no_mixed_derivative
#check @Kerr.Example.boundary_witness
#check @Kerr.Example.example_corner

#print Kerr.EM.FieldData
#print Kerr.EM.Solution
#print Kerr.EM.EndCondition
#print Kerr.EM.Magnetosphere
#check @Kerr.EM.Solution.representation
#check @Kerr.EM.Magnetosphere.pointwise
#check @Kerr.EM.force_free_extraction

#check @Kerr.EM.Solution.local_energy
#check @Kerr.EM.Solution.local_torque
#check @Kerr.EM.Solution.cap_current
#check @Kerr.Spin.horizon_extraction_iff
#check @Kerr.EM.Magnetosphere.conservation
#check @Kerr.EM.Magnetosphere.dissipation

#print Kerr.EndFlow
#check @Kerr.EndFlow.fixed_torque
#check @Kerr.EndFlow.at_half_speed
#check @Kerr.EM.Magnetosphere.peak
#check @Kerr.EndFlow.power_lower
#check @Kerr.EndFlow.square_bounds
#check @Kerr.EM.Magnetosphere.power_bounds
#check @Kerr.power_limit_bounds
#check @Kerr.EM.extinction_forces_concentration

#print Kerr.ZeroBand
#print Kerr.EM.Represented
#print Kerr.stream
#print Kerr.critical
#check @Kerr.Spin.light_formula
#check @Kerr.Spin.field_invariant
#check @Kerr.EM.Magnetosphere.magnetic_of_light
#check @Kerr.EM.Magnetosphere.two_lights
#check @Kerr.EM.FieldData.mixed
#check @Kerr.EM.Represented.closed
#check @Kerr.EM.Represented.force_identity
#check @Kerr.EM.solution_iff_stream
#check @Kerr.EM.Magnetosphere.light_conditions
#check @Kerr.EM.Solution.exceptional_rate
#check @Kerr.EM.Magnetosphere.no_radial_patch
#check @Kerr.EM.Magnetosphere.radial_variation

#print Kerr.Cone.Exact
#print Kerr.Cone.SquareLaw
#print Kerr.Cone.Example.profile
#print Kerr.Cone.Example.load
#check @Kerr.EM.Solution.radial_classification
#check @Kerr.Cone.Matches.current_vector
#check @Kerr.Cone.Matches.exact_iff
#check @Kerr.Cone.Matches.invariant
#check @Kerr.Cone.Matches.force_iff
#check @Kerr.Cone.Matches.bounded_iff
#check @Kerr.Cone.Example.as_loads
#check @Kerr.Cone.Example.solution
#check @Kerr.Cone.Example.timelike
#check @Kerr.Cone.Example.both_singular
#check @Kerr.Cone.Example.polar_singular
#check @Kerr.Cone.Example.bulk
#check @Kerr.Cone.Example.represented
#check @Kerr.Cone.Example.null_field_current
#check @Kerr.Cone.Example.one_end
#check @Kerr.Cone.Example.surface_eq
#check @Kerr.Cone.Example.opposite_powers

#print Kerr.EM.Bands
#check @Kerr.EM.Magnetosphere.infinity_angle
#check @Kerr.EM.Magnetosphere.extremal_angle
#check @Kerr.EM.Magnetosphere.corner
#check @Kerr.EM.Magnetosphere.corner_precise

#print Kerr.EM.axisXT
#check @Kerr.EM.Magnetosphere.ingoing_axis
#check @Kerr.EM.Magnetosphere.outgoing_axis
#check @Kerr.EM.Magnetosphere.extremal_axis
#check @Kerr.EM.Magnetosphere.subextreme_axis

#check @Kerr.EM.Magnetosphere.polar_power
#check @Kerr.EM.Magnetosphere.small_cap

#print Kerr.horizonFluxDerivative
#check @Kerr.EM.Magnetosphere.infinity_flux
#check @Kerr.EM.Magnetosphere.extremal_flux
#check @Kerr.EM.Magnetosphere.concentration

#print Kerr.Coeff
#print Kerr.PolarLoads
#print Kerr.cornerBox
#check @Kerr.EM.Magnetosphere.flux_growth
#check @Kerr.EM.Magnetosphere.order_obstruction
#check @Kerr.SignedBoundary.polar_current
#check @Kerr.SignedBoundary.polar_strict
#check @Kerr.SignedBoundary.polar_slopes
#check @Kerr.Slice.Regular.pole_order
#check @Kerr.Slice.Regular.slope_order
#check @Kerr.EM.Magnetosphere.no_order_box
#check @Kerr.EM.Magnetosphere.no_finite_box
#check @Kerr.EM.Magnetosphere.no_smooth_box

#print Kerr.EM.RegularPole
#print Kerr.EM.polarRate
#print Kerr.relativeFlux
#print Kerr.rayMate
#print Kerr.logPair
#check @Kerr.EM.Solution.polar_loads
#check @Kerr.EM.Magnetosphere.polar_field
#check @Kerr.EM.Magnetosphere.polar_toroidal
#check @Kerr.EM.Magnetosphere.no_smooth_corner
#check @Kerr.SignedBoundary.smooth_orders
#check @Kerr.EM.Magnetosphere.power_orders
#check @Kerr.EM.Magnetosphere.direct_log_law
#check @Kerr.EM.Magnetosphere.direct_log_finite

#print Kerr.SlopesTo
#check @Kerr.power_liminf
#check @Kerr.power_limit
#check @Kerr.strong_limit

#print axioms Kerr.extraction_at
#print axioms Kerr.energy_extraction
#print axioms Kerr.EM.force_free_extraction
#print axioms Kerr.EM.Magnetosphere.power_bounds
#print axioms Kerr.EM.solution_iff_stream
#print axioms Kerr.Cone.Example.opposite_powers
#print axioms Kerr.EM.Magnetosphere.no_smooth_corner
