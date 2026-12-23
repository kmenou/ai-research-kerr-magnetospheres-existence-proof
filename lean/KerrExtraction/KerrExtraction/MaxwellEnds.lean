import KerrExtraction.FirstIntegrals
import KerrExtraction.Lift
import KerrExtraction.Ends

/-!
# The signed end laws for a solution given by its components

The sign calculation only uses continuity of both loads for p > 0.
Continuity of the current through p = 0 then suffices for the energy
integrand. We do not require a nonzero axial flux density.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

theorem SignedBoundary.energy_continuous {K : Spin} {q : Slopes} {L : Loads}
    (h : SignedBoundary K q L) (hΩ : ContinuousOn L.Ω positiveLabels)
    (hH : ContinuousOn L.H labels) (h₀ : L.H 0 = 0) :
    ContinuousOn L.energy labels := by
  refine continuousOn_labels_of_axis
    ((continuousOn_const.mul hΩ).mul (hH.mono Ioc_subset_Icc_self)) ?_
  have hH' := ((hH _ zero_label).mono Ioc_subset_Icc_self).tendsto
  rw [h₀] at hH'
  have hlo : ∀ᶠ p in 𝓝[positiveLabels] 0, 0 ≤ L.Ω p := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (h.rotation hp).1.le
  have hhi : ∀ᶠ p in 𝓝[positiveLabels] 0, L.Ω p ≤ K.omegaH := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (h.rotation hp).2.le
  have he := (tendsto_const_nhds (x := -2 * Real.pi)).mul
    (bdd_le_mul_tendsto_zero hlo hhi hH')
  rw [mul_zero] at he
  rw [L.energy_axis h₀]
  exact he.congr fun _ => (mul_assoc _ _ _).symm

namespace EM

/-- The trace test applied directly to the supplied two-form F. -/
structure EndCondition (K : Spin) (Y : ℝ → Slice) (F : Tensor) (ε z : ℝ) : Prop where
  regular : (Y z).Regular
  flux : ∀ t ∈ positiveLabels, Tendsto (fun x => (Y x).P t) (𝓝[interior] z) (𝓝 ((Y z).P t))
  angular : ∀ t ∈ positiveLabels,
    Tendsto (fun x => (Y x).pt t) (𝓝[interior] z) (𝓝 ((Y z).pt t))
  bounded : ∀ t ∈ positiveLabels,
    BoundedAtEnd z (fun x => pull (K.jacobian ε x) (F (x,t)) 1 2)

/-- A conditional input to the force-free extraction theorem. There are
no scalar loads, end slopes, luminosities or signs supplied as data. -/
structure Magnetosphere (K : Spin) (Y : ℝ → Slice) (F : Tensor) : Prop extends Solution K Y F where
  infinity : EndCondition K Y F (-1) 0
  horizon : EndCondition K Y F 1 1

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x t z ε : ℝ}

theorem EndCondition.ray (h : EndCondition K Y F ε z) (hs : Solution K Y F) :
    RayEnd K Y (loads K Y F) ε z := by
  refine ⟨h.flux, h.angular, ?_⟩
  intro t ht
  obtain ⟨C, hc⟩ := h.bounded t ht
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc] with y hy hh
  rw [hs.representation hy ht] at hh
  exact hh

theorem Solution.loads_at_positive (h : Solution K Y F) :
    ContinuousOn (loads K Y F).Ω positiveLabels ∧ ContinuousOn (loads K Y F).H labels := by
  have hr := h.slices _ reference_mem
  exact ⟨(h.rotation_continuous reference_mem).comp
    (hr.angle_continuous.mono Ioc_subset_Icc_self) (fun _ hp => hr.angle_positive hp),
    h.chart.profile_continuous (h.poloidal_continuous reference_mem)⟩

namespace Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem all_slices (x : ℝ) (hx : x ∈ labels) : (Y x).Regular := by
  rcases hx.1.eq_or_lt with e | h₀
  · exact e ▸ h.infinity.regular
  rcases hx.2.eq_or_lt with e | h₁
  · exact e.symm ▸ h.horizon.regular
  exact h.slices x ⟨h₀,h₁⟩

theorem signed : SignedBoundary K (endSlopes K Y) (loads K Y F) := by
  have hc := h.loads_at_positive
  have he := And.intro hc.1 (hc.2.mono Ioc_subset_Icc_self)
  exact signed_of_traces h.infinity.regular h.horizon.regular
    ((h.infinity.ray h.toSolution).trace_positive (Or.inl rfl) h.all_slices he)
    ((h.horizon.ray h.toSolution).trace_positive (Or.inr rfl) h.all_slices he)

theorem continuous_energy : ContinuousOn (loads K Y F).energy labels :=
  h.signed.energy_continuous h.loads_at_positive.1 h.loads_at_positive.2 h.current_axis

/-- Extra axial data at one interior radius give a continuous rotation
profile, as needed for the separate theorems about the polar logarithm. -/
theorem regular_ends (ha : 0 < (Y reference).pt 0) : RegularEnds K Y (loads K Y F) :=
  ⟨h.all_slices, h.continuous_loads ha, h.infinity.ray h.toSolution, h.horizon.ray h.toSolution⟩

theorem pointwise (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    let Ω := rotation F (x,t)
    let H := poloidal K F (x,t)
    let g := blMetric K (x,t)
    0 < Ω ∧ Ω < K.omegaH ∧ H < 0 ∧
    0 < energyCurrent g (F (x,t)) 1 ∧ 0 < axialCurrent g (F (x,t)) 1 := by
  have hy := h.slices _ hx
  have hp := hy.positive ht
  have hr := hy.outward (K.radius_ext hx) h.signed ht
  have hw := h.signed.rotation hp
  dsimp only
  rw [h.rotation_eq hx ht, h.poloidal_eq hx ht, h.representation hx ht]
  exact ⟨hw.1, hw.2, h.signed.current_neg hp, hr.1, hr.2.1⟩

end Magnetosphere
end EM
end Kerr

