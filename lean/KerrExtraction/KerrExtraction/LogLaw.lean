import KerrExtraction.PolarLimit

/-!
# The extremal corner in the original angular flux coordinate

Only the compactified coordinate x varies in the horizon derivative. At
fixed p > 0 the derivative exists. Its size as p decreases prevents the
mixed derivative in the other order from being finite at the pole.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {p : ℝ}

/-- The one-sided x derivative of t(x,p) on the horizon. -/
def horizonAngleDerivative (Y : ℝ → Slice) (p : ℝ) :=
  derivWithin (fun x => (Y x).angle p) labels 1

theorem horizonAngle_axis (hy : ∀ x ∈ labels, (Y x).Regular) :
    HasDerivWithinAt (fun x => (Y x).angle 0) 0 labels 1 ∧ horizonAngleDerivative Y 0 = 0 := by
  have hd : HasDerivWithinAt (fun x => (Y x).angle 0) 0 labels 1 :=
    (hasDerivWithinAt_const 1 labels (0:ℝ)).congr_of_mem
      (fun _ hx => (hy _ hx).angle_axis) wall_mem
  exact ⟨hd, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)⟩

theorem angleSpeed_finite_part (he : K.b = 1)
    (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0) :
    Tendsto (fun p => angleSpeed K Y p / (Y 1).angle p - 2 * Real.log p)
      (𝓝[positiveLabels] 0)
      (𝓝 (-Real.log (4 * (Y 0).pt 0 * (Y 1).pt 0))) := by
  let t := (Y 1).angle
  let ℱ := 𝓝[positiveLabels] 0
  have ht : Tendsto t ℱ (𝓝 0) := (tendsto_nhdsWithin_iff.mp hi.angle_tendsto).1
  have hlog : Tendsto (fun p => t p * Real.log p) ℱ (𝓝 0) := by
    have hpl := Real.continuous_mul_log.continuousWithinAt (s := positiveLabels)
      (x := 0) |>.tendsto
    have hr := (hi.angle_axis_ratio h₁).mul hpl
    rw [zero_mul, mul_zero] at hr
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hn := hp.1.ne'
    unfold t
    field_simp
  have hf := ((ho.D_finite_part (K.betac 0) h₀).add (hi.D_finite_part (K.betac 1) h₁)).sub
    ((tendsto_const_nhds (x := (1/2:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub ht))
  have h2 := (tendsto_const_nhds (x := (2:ℝ))).sub ht
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have hz := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1/2:ℝ))).mul (ht.mul h2))
  have hr := ((hf.mul h2).add (hlog.mul h1)).div hz (by norm_num)
  rw [Spin.betac_zero, Spin.betac_one, he] at hr
  have hval : ((1/2 * Real.log (((Y 0).pt 0)⁻¹ / 2) + 0 +
      (1/2 * Real.log (((Y 1).pt 0)⁻¹ / 2) + 1/(1+1)) - 1/2 * (1-0)) * (2-0) +
      0 * (1-0)) / (1 - 1/2 * (0 * (2-0))) =
      -Real.log (4 * (Y 0).pt 0 * (Y 1).pt 0) := by
    rw [Real.log_div (inv_pos.mpr h₀).ne' (by norm_num),
      Real.log_div (inv_pos.mpr h₁).ne' (by norm_num), Real.log_inv, Real.log_inv,
      Real.log_mul (by positivity) h₁.ne', Real.log_mul (by norm_num) h₀.ne',
      show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hval] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have ha := hi.angle_positive hp
  have hn : t p ≠ 0 := ha.1.ne'
  have hs : 0 < 2 - t p := by unfold t; linarith [ha.2]
  have hz' : 1 - 1/2 * (t p * (2 - t p)) ≠ 0 := by
    change 1 - 1/2 * s (t p) ≠ 0
    linarith [s_le_one (t p)]
  have hd : 1 / s (t p) - K.betac 1 =
      (1 - 1/2 * (t p * (2-t p))) / (t p * (2-t p)) := by
    rw [Spin.betac_one, he, show (1:ℝ)+1 = 2 by norm_num, sub_div,
      mul_div_cancel_right₀ _ (mul_pos ha.1 hs).ne']
    rfl
  simp only [Pi.div_apply, angleSpeed, endSum, DLine]
  change _ = (_ / (1 / s (t p) - K.betac 1)) / t p - _
  rw [hd, Spin.betac_zero, Spin.betac_one, he]
  change _ = ((_ - 1/2 * (1 - t p)) / _) / _ - _
  have cc (u v w : ℝ) : u / (w / (t p * v)) / t p = u * v / w := by
    rw [div_div_eq_mul_div, div_right_comm _ w (t p), mul_left_comm u,
      mul_div_cancel_left₀ _ hn]
  rw [cc, eq_sub_iff_add_eq, eq_div_iff hz', add_mul, div_mul_cancel₀ _ hz']
  ring

/-- Logarithmic law and its exact finite part in the angular coordinate. -/
theorem extremal_log_law (h : RegularEnds K Y L) (he : K.a = 1)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0)
    (hc : ∀ p ∈ positiveLabels, BandBound K Y L 1 1 p) :
    (∀ p ∈ positiveLabels, HasDerivWithinAt (fun x => (Y x).angle p)
      (angleSpeed K Y p) labels 1) ∧
    Tendsto (fun p => horizonAngleDerivative Y p / (p * Real.log p))
      (𝓝[positiveLabels] 0) (𝓝 (2 / (Y 1).pt 0)) ∧
    Tendsto (fun p => horizonAngleDerivative Y p / (Y 1).angle p - 2 * Real.log p)
      (𝓝[positiveLabels] 0) (𝓝 (-Real.log (4 * (Y 0).pt 0 * (Y 1).pt 0))) := by
  have hb := K.b_eq_one_iff.mpr he
  have hd := fun p hp => h.angle_extreme hb hp (hc p hp)
  have heq : EqOn (horizonAngleDerivative Y) (angleSpeed K Y) positiveLabels :=
    fun p hp => (hd p hp).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)
  have ho := h.slices 0 zero_label
  have hi := h.slices 1 wall_mem
  refine ⟨hd, (angleSpeed_limit K ho hi h₀ h₁).congr' ?_,
    (angleSpeed_finite_part hb ho hi h₀ h₁).congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [heq hp]

theorem extremal_no_mixed_derivative (h : RegularEnds K Y L) (he : K.a = 1)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0)
    (hc : ∀ p ∈ positiveLabels, BandBound K Y L 1 1 p) :
    Tendsto (fun p => horizonAngleDerivative Y p / p) (𝓝[positiveLabels] 0) atBot ∧
    ¬ DifferentiableWithinAt ℝ (horizonAngleDerivative Y) labels 0 := by
  have hlim := (extremal_log_law h he h₀ h₁ hc).2.1
  have hi : Tendsto (fun p => horizonAngleDerivative Y p / p)
      (𝓝[positiveLabels] 0) atBot := by
    apply (log_at_axis.atBot_mul_pos (div_pos zero_lt_two h₁) hlim).congr'
    filter_upwards [log_ne_at_axis, self_mem_nhdsWithin] with p hp hp'
    have hn := hp'.1.ne'
    field_simp
  refine ⟨hi, ?_⟩
  intro hd
  haveI := positive_at_axis
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hl := (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
    (nhdsWithin_mono _ hs)
  apply not_tendsto_nhds_of_tendsto_atBot hi (derivWithin (horizonAngleDerivative Y) labels 0)
  apply hl.congr
  intro p
  rw [slope_def_field, (horizonAngle_axis h.slices).2, sub_zero, sub_zero]

end Kerr

