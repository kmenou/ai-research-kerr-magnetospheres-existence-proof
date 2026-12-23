import KerrExtraction.AngleLaw

/-!
# The axial logarithm

All limits in p are taken through 0 < p ≤ 1. The coefficient uses the
actual horizon polar flux derivative, with no small-spin approximation.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

theorem log_at_axis : Tendsto Real.log (𝓝[positiveLabels] 0) atBot :=
  Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono _ (fun _ hp => hp.1))

theorem log_ne_at_axis : ∀ᶠ p in 𝓝[positiveLabels] 0, Real.log p ≠ 0 := by
  filter_upwards [log_at_axis.eventually (eventually_lt_atBot (0 : ℝ))] with p hp
  exact hp.ne

namespace Slice.Regular

variable {Y : Slice} (h : Y.Regular)
include h

theorem angle_axis_ratio (h0 : 0 < Y.pt 0) :
    Tendsto (fun p => Y.angle p / p) (𝓝[positiveLabels] 0) (𝓝 (Y.pt 0)⁻¹) := by
  have hd := h.angle_deriv_of_ne zero_label (by rw [h.angle_axis]; exact h0.ne')
  rw [h.angle_axis] at hd
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hi := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ hs)
  apply hi.congr
  intro p
  rw [slope_def_field, h.angle_axis, sub_zero, sub_zero]

theorem s_axis_ratio (h0 : 0 < Y.pt 0) :
    Tendsto (fun p => s (Y.angle p) / p) (𝓝[positiveLabels] 0) (𝓝 (2 / Y.pt 0)) := by
  have ht := (tendsto_nhdsWithin_iff.mp h.angle_tendsto).1
  have hi := (h.angle_axis_ratio h0).mul ((tendsto_const_nhds (x := (2:ℝ))).sub ht)
  rw [sub_zero, inv_mul_eq_div] at hi
  exact hi.congr (fun _ => div_mul_eq_mul_div _ _ _)

theorem D_finite_part (β : ℝ) (h0 : 0 < Y.pt 0) :
    Tendsto (fun p => Y.D β p - 1/2 * Real.log p) (𝓝[positiveLabels] 0)
      (𝓝 (1/2 * Real.log ((Y.pt 0)⁻¹ / 2) + β)) := by
  have ht := (tendsto_nhdsWithin_iff.mp h.angle_tendsto).1
  have hi := (h.angle_axis_ratio h0).div ((tendsto_const_nhds (x := (2:ℝ))).sub ht)
    (by norm_num)
  rw [sub_zero] at hi
  have hl := hi.log (by positivity)
  have he := ((tendsto_const_nhds (x := (1/2 : ℝ))).mul hl).add
    ((tendsto_const_nhds (x := β)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub ht))
  rw [sub_zero, mul_one] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ha := h.angle_positive hp
  have hb : 0 < 2 - Y.angle p := by linarith [ha.2]
  simp only [Pi.div_apply, Slice.D, Function.comp_apply, polarPotential,
    Real.log_div (div_pos ha.1 hp.1).ne' hb.ne',
    Real.log_div ha.1.ne' hp.1.ne', Real.log_div ha.1.ne' hb.ne']
  ring

theorem D_axis_ratio (β : ℝ) (h0 : 0 < Y.pt 0) :
    Tendsto (fun p => Y.D β p / Real.log p) (𝓝[positiveLabels] 0) (𝓝 (1/2)) := by
  have hl := (h.D_finite_part β h0).mul (tendsto_inv_atBot_zero.comp log_at_axis)
  have he := hl.add (tendsto_const_nhds (x := (1/2:ℝ)))
  rw [mul_zero, zero_add] at he
  apply he.congr'
  filter_upwards [log_ne_at_axis] with p hp
  simp only [Function.comp_apply]
  field_simp
  ring

end Slice.Regular

variable {K : Spin} {Y : ℝ → Slice} {L : Loads}

theorem endSum_axis_ratio (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0) :
    Tendsto (fun p => endSum K Y p / Real.log p) (𝓝[positiveLabels] 0) (𝓝 1) := by
  have ht := (ho.D_axis_ratio (K.betac 0) h₀).add (hi.D_axis_ratio (K.betac 1) h₁)
  rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num] at ht
  apply ht.congr
  intro p
  rw [endSum, add_div]
  rfl

theorem angleSpeed_limit (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0) :
    Tendsto (fun p => angleSpeed K Y p / (p * Real.log p))
      (𝓝[positiveLabels] 0) (𝓝 (2 / (Y 1).pt 0)) := by
  have ht := (tendsto_nhdsWithin_iff.mp hi.angle_tendsto).1
  have hs : Tendsto (fun p => s ((Y 1).angle p)) (𝓝[positiveLabels] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht.mul ((tendsto_const_nhds (x := (2:ℝ))).sub ht)
  have hd := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := K.betac 1)).mul hs)
  rw [mul_zero, sub_zero] at hd
  have hg := ((tendsto_const_nhds (x := (1/2:ℝ))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub ht)).mul (tendsto_inv_atBot_zero.comp log_at_axis)
  have he := (((endSum_axis_ratio K ho hi h₀ h₁).sub hg).mul
    (hi.s_axis_ratio h₁)).div hd one_ne_zero
  rw [mul_zero, sub_zero, one_mul, div_one] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin, log_ne_at_axis] with p hp hl
  have hs' := (s_pos (hi.angle_positive hp)).ne'
  have hn := hp.1.ne'
  have hβ := (sub_pos.mpr ((mul_le_of_le_one_right (K.betac_nonneg 1)
    (s_le_one ((Y 1).angle p))).trans_lt (K.betac_lt_one 1))).ne'
  simp only [Pi.div_apply, Function.comp_apply, angleSpeed]
  rw [show 1 / s ((Y 1).angle p) - K.betac 1 =
    (1 - K.betac 1 * s ((Y 1).angle p)) / s ((Y 1).angle p) by
      rw [sub_div, mul_div_cancel_right₀ _ hs']]
  field_simp

end Kerr

