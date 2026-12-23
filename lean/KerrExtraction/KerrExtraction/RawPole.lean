import KerrExtraction.SmoothCorner
import KerrExtraction.AxisResidue

/-!
# Obtaining the polar load limits from one exterior sphere

At one radius the polar flux density is positive. The components F_Tt and
F_tφ have one-sided angular derivatives there. Continuity of F_rt suffices.
This supplies all the additional axial data used by the smoothness test.
-/

noncomputable section

open Set Filter Topology ContDiff

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x r b : ℝ}

/-- Minus the derivative of H at zero obtained from F_rt on one sphere. -/
def polarRate (K : Spin) (Y : ℝ → Slice) (F : Tensor) (x : ℝ) :=
  -(K.delta (K.radius x) / K.R (K.radius x) * F (x,0) 1 2) / ((Y x).pt 0 / 2)

structure RegularPole (F : Tensor) (x : ℝ) : Prop where
  positive : 0 < F (x,0) 2 3
  electric : DifferentiableWithinAt ℝ (fun t => F (x,t) 0 2) labels 0
  magnetic : DifferentiableWithinAt ℝ (fun t => F (x,t) 2 3) labels 0

namespace Solution

variable (h : Solution K Y F)
include h

theorem axis_current_rate (hx : x ∈ interior) (hv : 0 < F (x,0) 2 3) :
    Tendsto (fun p => -(loads K Y F).H p / p) (𝓝[positiveLabels] 0)
      (𝓝 (polarRate K Y F x)) := by
  have hy := h.slices _ hx
  have ht := hy.angle_tendsto
  rw [(h.potential _ hx _ zero_label).2] at hv
  have hc := ((h.angular _ hx 1 2 _ zero_label).mono Ioc_subset_Icc_self).tendsto
  have hs : Continuous (K.sigma (K.radius x)) := by unfold Spin.sigma s; fun_prop
  have hr := (hs.continuousWithinAt (s := positiveLabels) (x := 0)).tendsto
  rw [show K.sigma (K.radius x) 0 = K.R (K.radius x) by simp [Spin.sigma,s]] at hr
  have hu := (((tendsto_const_nhds (x := K.delta (K.radius x))).div hr
    (K.R_pos _).ne').mul hc).neg.div hy.axis_secant (half_pos hv).ne'
  apply (hu.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ha := hy.angle_positive hp
  have eq := h.poloidal_eq hx ha
  rw [hy.label_angle (Ioc_subset_Icc_self hp)] at eq
  simp only [Function.comp_apply, Pi.div_apply, hy.label_angle (Ioc_subset_Icc_self hp),
    ← eq, poloidal]
  rw [div_div_eq_mul_div]
  ring

theorem polar_loads (hx : x ∈ interior) (hp : RegularPole F x) :
    PolarLoads (loads K Y F) (rotation F (x,0)) (polarRate K Y F x) := by
  refine ⟨h.axis_current_rate hx hp.positive,?_⟩
  have hy := h.slices _ hx
  have hv := hp.positive
  rw [(h.potential _ hx _ zero_label).2] at hv
  have ha := hy.angle_deriv_of_ne zero_label (by rw [hy.angle_axis]; exact hv.ne')
  have hω : DifferentiableWithinAt ℝ (fun t => rotation F (x,t)) labels 0 :=
    hp.electric.div hp.magnetic hp.positive.ne'
  have hω' := hω.hasDerivWithinAt
  have he := hω'.comp_of_eq 0 ha (fun _ ht => hy.angle_mem ht) hy.angle_axis.symm
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hu => ⟨Ioc_subset_Icc_self hu,hu.1.ne'⟩
  refine ⟨_, ((hasDerivWithinAt_iff_tendsto_slope.mp he).mono_left
    (nhdsWithin_mono _ hs)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hm
  simp only [slope_def_field, Function.comp_apply, hy.angle_axis, sub_zero]
  rw [h.rotation_eq hx (hy.angle_positive hm), hy.label_angle (Ioc_subset_Icc_self hm)]

end Solution

namespace Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem polar_field (hx : x ∈ interior) (hp : RegularPole F x) :
    0 < rotation F (x,0) ∧ rotation F (x,0) < K.omegaH ∧ K.omegaH ≤ polarRate K Y F x :=
  h.signed.polar_strict h.infinity.regular h.horizon.regular (h.polar_loads hx hp)

theorem polar_toroidal (hx : x ∈ interior) (hp : 0 < F (x,0) 2 3) :
    K.omegaH ≤ polarRate K Y F x ∧ F (x,0) 1 2 < 0 := by
  have hb := h.signed.polar_current h.infinity.regular h.horizon.regular
    (h.axis_current_rate hx hp)
  refine ⟨hb,?_⟩
  have hh := K.omegaH_pos.trans_le hb
  rw [(h.potential _ hx _ zero_label).2] at hp
  have hc := div_pos (K.delta_pos (K.radius_ext hx)) (K.R_pos (K.radius x))
  unfold polarRate at hh
  rw [lt_div_iff₀ (half_pos hp), zero_mul, neg_pos] at hh
  exact neg_of_mul_neg_right hh hc.le

/-- No assumed load limits, no nonzero horizon or infinity polar density.
The unknown is the actual angular flux map on the compact domain. -/
theorem no_smooth_corner (ha : K.a = 1) (hc : Bands K F 1 1)
    (hx : x ∈ interior) (hp : RegularPole F x) (hr : r < 1) (hb : b ∈ positiveLabels) :
    ¬ ContDiffOn ℝ ∞ (psi Y) (cornerBox r b) :=
  h.no_smooth_box ha hc (h.polar_loads hx hp) hr hb

end Magnetosphere
end Kerr.EM

