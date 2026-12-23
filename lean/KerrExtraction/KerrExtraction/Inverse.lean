import KerrExtraction.Slice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic polar slope

Invert the angular flux map on the closed hemisphere. Derivatives at the wall
are relative derivatives. No smooth inverse is assumed in advance.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

/-- The angular potential in §1, before substituting the inverse flux map. -/
def polarPotential (β t : ℝ) : ℝ :=
  1 / 2 * Real.log (t / (2 - t)) + β * (1 - t)

theorem polar_deriv (β : ℝ) {t : ℝ} (ht : t ∈ positiveLabels) :
    HasDerivAt (polarPotential β) (1 / s t - β) t := by
  have hp : 0 < 2 - t := by linarith [ht.2]
  have hid := hasDerivAt_id' t
  have hd := (hid.fun_div (hid.const_sub 2) hp.ne').log (div_pos ht.1 hp).ne'
  convert (hd.const_mul (1 / 2 : ℝ)).fun_add ((hid.const_sub 1).const_mul β) using 1
  unfold s
  have hn := ht.1.ne'
  field_simp
  ring

namespace Slice

/-- The angular coordinate of a prescribed flux label on a regular slice. -/
def angle (Y : Slice) := Function.invFunOn Y.P labels

def D (Y : Slice) (β : ℝ) := polarPotential β ∘ Y.angle

/-- The slope ∂D/∂ℓ at ℓ = log p. The value at p = 0 is a separate convention. -/
def slopeAt (Y : Slice) (β p : ℝ) : ℝ := p * derivWithin (Y.D β) labels p

def logPotential (Y : Slice) (β : ℝ) := Y.D β ∘ Real.exp

namespace Regular

variable {Y : Slice} (h : Y.Regular)
include h

theorem angle_mem {p : ℝ} (hp : p ∈ labels) : Y.angle p ∈ labels :=
  (Function.invFunOn_pos (h.onto p hp)).1

theorem label_angle {p : ℝ} (hp : p ∈ labels) : Y.P (Y.angle p) = p :=
  (Function.invFunOn_pos (h.onto p hp)).2

theorem angle_label {t : ℝ} (ht : t ∈ labels) : Y.angle (Y.P t) = t :=
  h.strictMono.injOn.leftInvOn_invFunOn ht

theorem angle_axis : Y.angle 0 = 0 := by
  simpa only [h.axis] using h.angle_label zero_label

theorem angle_wall : Y.angle 1 = 1 := by
  simpa only [h.wall] using h.angle_label wall_mem

theorem angle_positive {p : ℝ} (hp : p ∈ positiveLabels) :
    Y.angle p ∈ positiveLabels := by
  have hm := h.angle_mem (Ioc_subset_Icc_self hp)
  refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
  intro he
  have ht := h.label_angle (Ioc_subset_Icc_self hp)
  rw [← he, h.axis] at ht
  exact hp.1.ne ht

theorem angle_continuous : ContinuousOn Y.angle labels := by
  refine continuousOn_iff_isClosed.mpr (fun S hS => ?_)
  refine ⟨Y.P '' (labels ∩ S), ((isCompact_Icc.inter_right hS).image_of_continuousOn
    (h.continuous.mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · exact fun hp => ⟨⟨Y.angle p, ⟨h.angle_mem hp.2, hp.1⟩, h.label_angle hp.2⟩, hp.2⟩
  · rintro ⟨⟨t, ⟨ht, htS⟩, rfl⟩, hp⟩
    exact ⟨show Y.angle (Y.P t) ∈ S from (h.angle_label ht).symm ▸ htS, hp⟩

theorem angle_deriv_of_ne {p : ℝ} (hp : p ∈ labels) (hn : Y.pt (Y.angle p) ≠ 0) :
    HasDerivWithinAt Y.angle (Y.pt (Y.angle p))⁻¹ labels p := by
  have ht : Tendsto Y.angle (𝓝[labels \ {p}] p) (𝓝[labels \ {Y.angle p}] (Y.angle p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(h.angle_continuous p hp).mono
      (diff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨h.angle_mem hz.1, ?_⟩
    intro he
    exact hz.2 ((h.label_angle hz.1).symm.trans
      ((congrArg Y.P (show Y.angle z = Y.angle p from he)).trans (h.label_angle hp)))
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp (h.angular _ (h.angle_mem hp))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply ((hd.comp ht).inv₀ hn).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply, slope_def_field, h.label_angle hp,
    h.label_angle hz.1, inv_div]

theorem angle_deriv {p : ℝ} (hp : p ∈ positiveLabels) :
    HasDerivWithinAt Y.angle (Y.pt (Y.angle p))⁻¹ labels p :=
  h.angle_deriv_of_ne (Ioc_subset_Icc_self hp) (h.pt_pos _ (h.angle_positive hp)).ne'

theorem D_deriv (β : ℝ) {p : ℝ} (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (Y.D β) ((1 / s (Y.angle p) - β) * (Y.pt (Y.angle p))⁻¹)
      labels p :=
  (polar_deriv β (h.angle_positive hp)).comp_hasDerivWithinAt p (h.angle_deriv hp)

theorem slope_formula (β : ℝ) {p : ℝ} (hp : p ∈ positiveLabels) :
    Y.slopeAt β p = p * (1 - β * s (Y.angle p)) / (s (Y.angle p) * Y.pt (Y.angle p)) := by
  rw [slopeAt, (h.D_deriv β hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p
    (Ioc_subset_Icc_self hp))]
  have hn := (s_pos (h.angle_positive hp)).ne'
  have hm := (h.pt_pos _ (h.angle_positive hp)).ne'
  field_simp


theorem slope_pos {β p : ℝ} (hb : 0 ≤ β) (hb' : β < 1) (hp : p ∈ positiveLabels) :
    0 < Y.slopeAt β p := by
  rw [h.slope_formula β hp]
  have ht := h.angle_positive hp
  have he := mul_le_of_le_one_right hb (s_le_one (Y.angle p))
  exact div_pos (mul_pos hp.1 (sub_pos.mpr (he.trans_lt hb')))
    (mul_pos (s_pos ht) (h.pt_pos _ ht))

theorem slope_continuous (β : ℝ) : ContinuousOn (Y.slopeAt β) positiveLabels := by
  have hc := h.angle_continuous.mono Ioc_subset_Icc_self
  have hs : ContinuousOn (fun p => s (Y.angle p)) positiveLabels :=
    hc.mul (continuousOn_const.sub hc)
  have hv : ContinuousOn (fun p => Y.pt (Y.angle p)) positiveLabels :=
    h.continuous_pt.comp hc (fun _ hp => h.angle_mem (Ioc_subset_Icc_self hp))
  apply ContinuousOn.congr _ (fun _ hp => h.slope_formula β hp)
  exact (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul hs))).div
    (hs.mul hv) (fun _ hp =>
      (mul_pos (s_pos (h.angle_positive hp)) (h.pt_pos _ (h.angle_positive hp))).ne')

/-- The definition really is a logarithmic derivative, also at ℓ = 0. -/
theorem log_deriv (β : ℝ) {p : ℝ} (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (Y.logPotential β) (Y.slopeAt β p) (Iic 0) (Real.log p) := by
  have hexp : MapsTo Real.exp (Iic 0) labels := by
    intro u hu
    exact ⟨(Real.exp_pos u).le, Real.exp_le_one_iff.mpr hu⟩
  have hd : HasDerivWithinAt (Y.D β) (derivWithin (Y.D β) labels p) labels
      (Real.exp (Real.log p)) := by
    rw [Real.exp_log hp.1, (h.D_deriv β hp).derivWithin
      (uniqueDiffOn_Icc zero_lt_one p (Ioc_subset_Icc_self hp))]
    exact h.D_deriv β hp
  have he := hd.comp _ (Real.hasDerivAt_exp _).hasDerivWithinAt hexp
  rw [Real.exp_log hp.1, mul_comm] at he
  exact he

theorem log_wall (β : ℝ) : Y.logPotential β 0 = 0 := by
  simp [logPotential, D, Real.exp_zero, h.angle_wall, polarPotential, show (2 : ℝ) - 1 = 1 by norm_num]

end Regular

end Slice

end Kerr

