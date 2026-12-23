import KerrExtraction.Inverse

/-!
# The polar limit

The logarithm has no physical value at p = 0. If the polar flux derivative
is nonzero, the logarithmic slope nevertheless tends to one half.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

theorem continuousOn_labels_of_axis {f : ℝ → ℝ} (hf : ContinuousOn f positiveLabels)
    (h0 : Tendsto f (𝓝[positiveLabels] 0) (𝓝 (f 0))) : ContinuousOn f labels := by
  rw [labels, ← Ioc_insert_left zero_le_one]
  intro p hp
  rw [continuousWithinAt_insert]
  rcases hp with rfl | h
  · exact h0
  · exact hf p h

theorem positive_at_axis : (𝓝[positiveLabels] 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, positiveLabels, closure_Ioc zero_ne_one]
  exact zero_label

theorem equal_at_axis {f g : ℝ → ℝ} (hf : ContinuousOn f labels)
    (hg : ContinuousOn g labels) (he : EqOn f g positiveLabels) : f 0 = g 0 := by
  haveI := positive_at_axis
  exact tendsto_nhds_unique_of_eventuallyEq ((hf 0 zero_label).mono Ioc_subset_Icc_self)
    ((hg 0 zero_label).mono Ioc_subset_Icc_self)
    (by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact he hp)

namespace Slice

/-- Extension by one half, justified if the polar derivative is positive. -/
def q (Y : Slice) (β p : ℝ) : ℝ := if p = 0 then 1 / 2 else Y.slopeAt β p

@[simp] theorem q_axis (Y : Slice) (β : ℝ) : Y.q β 0 = 1 / 2 := if_pos rfl

theorem q_of_pos (Y : Slice) (β : ℝ) {p : ℝ} (hp : p ∈ positiveLabels) :
    Y.q β p = Y.slopeAt β p := if_neg hp.1.ne'

namespace Regular

variable {Y : Slice} (h : Y.Regular)
include h

theorem angle_tendsto : Tendsto Y.angle (𝓝[positiveLabels] 0) (𝓝[positiveLabels] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [h.angle_axis] using
      ((h.angle_continuous 0 zero_label).mono Ioc_subset_Icc_self).tendsto
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact h.angle_positive hp

theorem slope_limit (β : ℝ) (h0 : 0 < Y.pt 0) :
    Tendsto (Y.slopeAt β) (𝓝[positiveLabels] 0) (𝓝 (1 / 2)) := by
  have ht := h.angle_tendsto
  have ha := tendsto_nhdsWithin_iff.mp ht |>.1
  have hv := ((h.continuous_pt 0 zero_label).mono Ioc_subset_Icc_self).tendsto.comp ht
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp (h.angular 0 zero_label)
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hsec := (hd.mono_left (nhdsWithin_mono _ hs)).comp ht
  have hlim : Tendsto (fun p => slope Y.P 0 (Y.angle p) *
      (1 - β * s (Y.angle p)) / ((2 - Y.angle p) * Y.pt (Y.angle p)))
      (𝓝[positiveLabels] 0) (𝓝 (Y.pt 0 * (1 - β * s 0) / ((2 - 0) * Y.pt 0))) := by
    exact (hsec.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (ha.mul (tendsto_const_nhds.sub ha))))).div
      ((tendsto_const_nhds.sub ha).mul hv) (by simp [h0.ne'])
  rw [show Y.pt 0 * (1 - β * s 0) / ((2 - 0) * Y.pt 0) = 1 / 2 by
    simp only [s, zero_mul, mul_zero, sub_zero, mul_one]; field_simp] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [slope_def_field, h.label_angle (Ioc_subset_Icc_self hp), h.axis, sub_zero,
    sub_zero, h.slope_formula β hp]
  unfold s
  rw [div_mul_eq_mul_div, div_div, ← mul_assoc (Y.angle p) (2 - Y.angle p)]

theorem q_continuous (β : ℝ) (h0 : 0 < Y.pt 0) : ContinuousOn (Y.q β) labels := by
  apply continuousOn_labels_of_axis
  · exact (h.slope_continuous β).congr (fun _ hp => Y.q_of_pos β hp)
  · rw [q_axis]
    apply (h.slope_limit β h0).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (Y.q_of_pos β hp).symm

theorem q_pos {β p : ℝ} (hb : 0 ≤ β) (hb' : β < 1) (hp : p ∈ labels) :
    0 < Y.q β p := by
  rcases hp.1.eq_or_lt with he | hpos
  · rw [← he, q_axis]
    norm_num
  · rw [Y.q_of_pos β ⟨hpos, hp.2⟩]
    exact h.slope_pos hb hb' ⟨hpos, hp.2⟩

end Regular
end Slice
end Kerr

