import KerrExtraction.LogLaw

/-!
# Corner obstruction even for vanishing polar densities

Every regular angular flux map sends a small positive flux to a small
positive angle. This alone makes the end potential diverge. A second
estimate uses only a finite polar derivative, which can be zero.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {Z : Slice} {p : ℝ}

theorem Slice.Regular.D_at_axis (h : Z.Regular) (β : ℝ) :
    Tendsto (Z.D β) (𝓝[positiveLabels] 0) atBot := by
  have ht := (tendsto_nhdsWithin_iff.mp h.angle_tendsto).1
  have hlog := log_at_axis.comp h.angle_tendsto
  have hrest := (((tendsto_const_nhds (x := (2 : ℝ))).sub ht).log (by norm_num))
    |>.const_mul (-1/2)
  apply ((hlog.const_mul_atBot (show (0:ℝ) < 1/2 by norm_num)).atBot_add hrest
    |>.atBot_add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul β)).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ha := h.angle_positive hp
  have hn : 0 < 2 - Z.angle p := by linarith [ha.2]
  simp only [Function.comp_apply, Slice.D, polarPotential, Real.log_div ha.1.ne' hn.ne']
  ring

/-- A C¹ angular flux map cannot have its inverse vanish faster than p. -/
theorem Slice.Regular.inverse_linear_bound (h : Z.Regular) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝[positiveLabels] 0, c ≤ Z.angle p / p := by
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hd := ((hasDerivWithinAt_iff_tendsto_slope.mp (h.angular 0 zero_label)).mono_left
    (nhdsWithin_mono _ hs)).comp h.angle_tendsto
  let B := |Z.pt 0| + 1
  have hb : 0 < B := by unfold B; positivity
  have hb' : Z.pt 0 < B := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨1 / B, one_div_pos.mpr hb, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hd.eventually_lt_const hb'] with p hp hp'
  have ha := (h.angle_positive hp).1
  rw [Function.comp_apply, slope_def_field, h.axis, h.label_angle (Ioc_subset_Icc_self hp),
    sub_zero, sub_zero, div_lt_iff₀ ha] at hp'
  rw [div_le_div_iff₀ hb hp.1, one_mul, mul_comm]
  exact hp'.le

/-- Derivative divided by the horizon angle, without a nonzero-pole condition. -/
theorem angleSpeed_relative (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular) :
    Tendsto (fun p => angleSpeed K Y p / (Y 1).angle p) (𝓝[positiveLabels] 0) atBot := by
  let t := (Y 1).angle
  have ht := (tendsto_nhdsWithin_iff.mp hi.angle_tendsto).1
  have hN := ((ho.D_at_axis (K.betac 0)).atBot_add_atBot (hi.D_at_axis (K.betac 1))).atBot_add
    (((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul (-1/2))
  have h2 := (tendsto_const_nhds (x := (2:ℝ))).sub ht
  have hD := h2.div ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((ht.mul h2).const_mul (K.betac 1))) (by norm_num)
  apply (hN.atBot_mul_pos (by norm_num) hD).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ha := hi.angle_positive hp
  have hn := ha.1.ne'
  have hs := (s_pos ha).ne'
  have hp' := (polar_deriv_pos K 1 ha).ne'
  have hw : 1 - K.betac 1 * s (t p) ≠ 0 := by
    have he : 1 - K.betac 1 * s (t p) = (1 / s (t p) - K.betac 1) * s (t p) := by
      rw [sub_mul, div_mul_cancel₀ _ hs]
    rw [he]
    exact mul_ne_zero hp' hs
  have hc : (2 - t p) / (1 - K.betac 1 * s (t p)) =
      1 / (1 / s (t p) - K.betac 1) / t p := by
    rw [eq_div_iff hn, div_mul_eq_mul_div, eq_div_iff hp', div_mul_eq_mul_div,
      div_eq_iff hw, one_mul, mul_comm (2 - t p)]
    change s (t p) * (1 / s (t p) - K.betac 1) = _
    rw [mul_sub, mul_div_cancel₀ _ hs, mul_comm]
  change (_ + -1/2 * (1 - t p)) * ((2 - t p) / (1 - K.betac 1 * s (t p))) = _
  rw [hc]
  simp only [angleSpeed, endSum, DLine, t, mul_div_assoc', mul_one, neg_div, neg_mul,
    sub_eq_add_neg]

theorem angleSpeed_div_label (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular) :
    Tendsto (fun p => angleSpeed K Y p / p) (𝓝[positiveLabels] 0) atBot := by
  obtain ⟨c, hc, hg⟩ := hi.inverse_linear_bound
  have hf := angleSpeed_relative K ho hi
  apply tendsto_atBot_mono' _ _ (hf.atBot_mul_const hc)
  filter_upwards [hg, hf.eventually (eventually_le_atBot (0:ℝ)), self_mem_nhdsWithin]
    with p hp hq hp'
  have ha := (hi.angle_positive hp').1.ne'
  have h := mul_le_mul_of_nonpos_left hp hq
  rwa [← mul_div_assoc, div_mul_cancel₀ _ ha] at h

end Kerr

