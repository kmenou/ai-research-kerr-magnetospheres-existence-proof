import KerrExtraction.WeakPole
import KerrExtraction.MaxwellEnds

/-!
# The corner directly from a force-free field

The extra radial control here is a bound on each *fixed* angular band.
It may deteriorate arbitrarily as the band approaches the pole.
There is no premise about the existence or continuity of Ω on the axis.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.EM

def Bands (K : Spin) (F : Tensor) (ε z : ℝ) : Prop :=
  ∀ u ∈ positiveLabels, ∃ C, ∀ᶠ x in 𝓝[interior] z, ∀ t ∈ Icc u 1,
    |pull (K.jacobian ε x) (F (x,t)) 1 2| ≤ C

namespace Magnetosphere

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {ε z p : ℝ}
  (h : Magnetosphere K Y F)
include h

theorem band (hz : z ∈ labels) (hr : EndCondition K Y F ε z) (hc : Bands K F ε z)
    (hp : p ∈ positiveLabels) : BandBound K Y (loads K Y F) ε z p := by
  apply (hr.ray h.toSolution).band_of_fixed hz h.all_slices hp
  intro a ha
  obtain ⟨C, hb⟩ := hc a ha
  refine ⟨C, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with x hx hx'
  intro t ht
  have hw := hx t ht
  rw [h.representation hx' (show t ∈ positiveLabels from ⟨ha.1.trans_le ht.1, ht.2⟩)] at hw
  exact hw

theorem infinity_angle (hc : Bands K F (-1) 0) (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (fun x => (Y x).angle p) 0 labels 0 := by
  have hd := remainderD_flat (Or.inl rfl) h.all_slices h.signed h.loads_at_positive.2
    (fun _ hu => defect_outer h.signed hu) hp (h.band zero_label h.infinity hc hp)
  have hf : HasDerivWithinAt (fun x => DLine K Y x p) 0 labels 0 := by
    simpa only [mul_zero, zero_div, zero_mul] using DLine_deriv hd K.radialRate_deriv_zero
  have ht := h.infinity.regular.angle_positive hp
  have hi := inverse_polar_variation (K := K) (Or.inl rfl)
    ((h.infinity.ray h.toSolution).angle_limit zero_label h.all_slices hp) ht
    (polar_deriv_pos K 0 ht).ne' (K.betac_deriv 0) hf
  simpa only [mul_zero, zero_div, zero_mul, sub_zero] using hi

theorem extremal_angle (he : K.a = 1) (hc : Bands K F 1 1) (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (fun x => (Y x).angle p) (angleSpeed K Y p) labels 1 := by
  have hb := K.b_eq_one_iff.mpr he
  have hd := remainderD_flat (Or.inr ⟨rfl, hb⟩) h.all_slices h.signed h.loads_at_positive.2
    (fun _ hu => defect_inner h.signed hu) hp (h.band wall_mem h.horizon hc hp)
  have hf : HasDerivWithinAt (fun x => DLine K Y x p) (endSum K Y p) labels 1 := by
    simpa only [one_mul, div_self K.omegaH_pos.ne'] using
      DLine_deriv hd (K.radialRate_deriv_extreme hb)
  have ht := h.horizon.regular.angle_positive hp
  have hβ : HasDerivAt K.betac (1/2) 1 := by
    convert K.betac_deriv 1 using 1
    rw [Spin.B_one, hb]
    norm_num
  exact inverse_polar_variation (K := K) (Or.inr ⟨rfl, hb⟩)
    ((h.horizon.ray h.toSolution).angle_limit wall_mem h.all_slices hp) ht
    (polar_deriv_pos K 1 ht).ne' hβ hf

theorem angular_speed (he : K.a = 1) (hc : Bands K F 1 1) :
    EqOn (horizonAngleDerivative Y) (angleSpeed K Y) positiveLabels :=
  fun _ hp => (h.extremal_angle he hc hp).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)

/-- The singular mixed derivative persists even if either polar derivative is zero. -/
theorem corner (he : K.a = 1) (hc : Bands K F 1 1) :
    Tendsto (fun p => horizonAngleDerivative Y p / (Y 1).angle p)
      (𝓝[positiveLabels] 0) atBot ∧
    Tendsto (fun p => horizonAngleDerivative Y p / p) (𝓝[positiveLabels] 0) atBot ∧
    ¬ DifferentiableWithinAt ℝ (horizonAngleDerivative Y) labels 0 := by
  have ho := h.infinity.regular
  have hi := h.horizon.regular
  have hl : Tendsto (fun p => horizonAngleDerivative Y p / p)
      (𝓝[positiveLabels] 0) atBot := by
    apply (angleSpeed_div_label K ho hi).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [h.angular_speed he hc hp]
  refine ⟨(angleSpeed_relative K ho hi).congr' ?_, hl, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    rw [h.angular_speed he hc hp]
  intro hd
  haveI := positive_at_axis
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hq := (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
    (nhdsWithin_mono _ hs)
  apply not_tendsto_nhds_of_tendsto_atBot hl (derivWithin (horizonAngleDerivative Y) labels 0)
  apply hq.congr
  intro p
  rw [slope_def_field, (horizonAngle_axis h.all_slices).2, sub_zero, sub_zero]

theorem corner_precise (he : K.a = 1) (hc : Bands K F 1 1)
    (ho : 0 < (Y 0).pt 0) (hi : 0 < (Y 1).pt 0) :
    Tendsto (fun p => horizonAngleDerivative Y p / (p * Real.log p))
      (𝓝[positiveLabels] 0) (𝓝 (2 / (Y 1).pt 0)) ∧
    Tendsto (fun p => horizonAngleDerivative Y p / (Y 1).angle p - 2 * Real.log p)
      (𝓝[positiveLabels] 0) (𝓝 (-Real.log (4 * (Y 0).pt 0 * (Y 1).pt 0))) := by
  have hb := K.b_eq_one_iff.mpr he
  refine ⟨(angleSpeed_limit K h.infinity.regular h.horizon.regular ho hi).congr' ?_,
    (angleSpeed_finite_part hb h.infinity.regular h.horizon.regular ho hi).congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [h.angular_speed he hc hp]

end Magnetosphere
end Kerr.EM

