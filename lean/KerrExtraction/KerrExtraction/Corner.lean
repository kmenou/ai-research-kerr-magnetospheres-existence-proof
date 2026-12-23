import KerrExtraction.DoubleEnd

/-!
# Consequences of the double-root identity

When both polar flux derivatives are nonzero, ∂ₓq on the extremal horizon
has positive-label limit one. The axial slope q(x,0) is constantly one half
when every slice has a nonzero polar derivative. Thus ∂ₓq is discontinuous
at this corner. At the wall, a radial derivative of the actual angular
flux density follows with no extra radial smoothness assumption.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε : ℝ}

theorem RayEnd.wall_control (h : RayEnd K Y L ε z) (hz : z ∈ labels)
    (hy : ∀ x ∈ labels, (Y x).Regular) : ControlledLine K Y L ε z 1 := by
  constructor
  · unfold vLine
    rw [(hy z hz).angle_wall]
    apply (h.angular 1 wall_label).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hy x (Ioo_subset_Icc_self hx)).angle_wall]
  · obtain ⟨C, hc⟩ := h.bounded 1 wall_label
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hc] with x hx h'
    rw [chartLine, (hy x (Ioo_subset_Icc_self hx)).angle_wall]
    exact h'

theorem wall_q (K : Spin) (h : (Y x).Regular) :
    qLine K Y 1 x = 1 / (K.B x * (Y x).pt 1) := by
  rw [qLine, Slice.q_of_pos _ _ wall_label, h.slope_formula _ wall_label, h.angle_wall]
  have hs : s 1 = 1 := by norm_num [s]
  rw [hs, one_mul, one_mul, mul_one, Spin.betac]
  have hv := (h.pt_pos _ wall_label).ne'
  have hd := (K.B_pos x).ne'
  field_simp
  unfold Spin.B
  ring

theorem wall_density (K : Spin) (h : (Y x).Regular) :
    (Y x).pt 1 = (K.B x * qLine K Y 1 x)⁻¹ := by
  rw [wall_q K h]
  have hd := (K.B_pos x).ne'
  have hv := (h.pt_pos _ wall_label).ne'
  field_simp

/-- Translate the derivative of q into that of the density at the wall. -/
theorem wall_derivative {d : ℝ} (hy : ∀ x ∈ labels, (Y x).Regular) (hz : z ∈ labels)
    (hd : HasDerivWithinAt (qLine K Y 1) d labels z) :
    HasDerivWithinAt (fun x => (Y x).pt 1)
      (-(2 * K.b * z * qLine K Y 1 z + K.B z * d) /
        (K.B z * qLine K Y 1 z)^2) labels z := by
  have hp : 0 < qLine K Y 1 z :=
    (hy z hz).q_pos (K.betac_nonneg z) (K.betac_lt_one z) wall_mem
  have hi := (((K.B_deriv z).hasDerivWithinAt).mul hd).inv
    (mul_pos (K.B_pos z) hp).ne'
  exact hi.congr_of_mem (fun _ hx => wall_density K (hy _ hx)) hz

theorem RegularEnds.wall_infinity (h : RegularEnds K Y L) :
    HasDerivWithinAt (fun x => (Y x).pt 1) 0 labels 0 := by
  have hd := qLine_deriv_infinity h.slices h.signed wall_label
    (h.infinity.wall_control zero_label h.slices)
  simpa only [mul_zero, zero_mul, add_zero, neg_zero, zero_div] using
    wall_derivative h.slices zero_label hd

theorem RegularEnds.wall_extreme (h : RegularEnds K Y L) (he : K.b = 1) :
    HasDerivWithinAt (fun x => (Y x).pt 1)
      (-((2 + qLine K Y 1 0 / qLine K Y 1 1) * (Y 1).pt 1)) labels 1 := by
  have hd := qLine_deriv_extreme he h.slices h.signed wall_label
    (h.horizon.wall_control wall_mem h.slices)
  have hn : qLine K Y 1 1 ≠ 0 := (h.signed.inner_pos 1 wall_label).ne'
  convert wall_derivative h.slices wall_mem hd using 1
  rw [wall_density K (h.slices 1 wall_mem), Spin.B_one, he]
  field_simp
  ring

theorem RegularEnds.wall_extreme_strict (h : RegularEnds K Y L) (he : K.b = 1) :
    derivWithin (fun x => (Y x).pt 1) labels 1 < -2 * (Y 1).pt 1 := by
  rw [(h.wall_extreme he).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)]
  have hq : 0 < qLine K Y 1 0 / qLine K Y 1 1 :=
    div_pos (h.signed.outer_pos 1 wall_label) (h.signed.inner_pos 1 wall_label)
  linarith [mul_pos hq ((h.slices 1 wall_mem).pt_pos _ wall_label)]

/-- A radius-independent angular profile cannot have both regular charts at
extremality. In fact a radially constant wall density alone suffices to rule it out. -/
theorem no_constant_wall (he : K.b = 1) (h : RegularEnds K Y L)
    (hf : ∀ x ∈ labels, (Y x).pt 1 = (Y 1).pt 1) : False := by
  have hd : HasDerivWithinAt (fun x => (Y x).pt 1) 0 labels 1 :=
    (hasDerivWithinAt_const 1 labels ((Y 1).pt 1)).congr_of_mem hf wall_mem
  have he' := h.wall_extreme_strict he
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)] at he'
  linarith [(h.slices 1 wall_mem).pt_pos 1 wall_label]

/-- The derivative is with respect to the compact radius, at fixed p. -/
def horizonSlopeDerivative (K : Spin) (Y : ℝ → Slice) (p : ℝ) :=
  derivWithin (qLine K Y p) labels 1

theorem slope_axis_const (K : Spin) (Y : ℝ → Slice) :
    horizonSlopeDerivative K Y 0 = 0 := by
  have e : qLine K Y 0 = fun _ => 1/2 := funext fun _ => Slice.q_axis _ _
  rw [horizonSlopeDerivative, e]
  exact (hasDerivWithinAt_const 1 labels (1/2 : ℝ)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)

theorem horizon_slope_limit (he : K.b = 1) (hy : ∀ x ∈ labels, (Y x).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L)
    (h₀ : 0 < (Y 0).pt 0) (h₁ : 0 < (Y 1).pt 0)
    (h : ∀ p ∈ positiveLabels, ControlledLine K Y L 1 1 p) :
    Tendsto (horizonSlopeDerivative K Y) (𝓝[positiveLabels] 0) (𝓝 1) := by
  have hr := endSlopes_regular K (hy 0 zero_label) (hy 1 wall_mem) h₀ h₁
  have hc := (((hr.outer.add hr.inner) 0 zero_label).mono Ioc_subset_Icc_self).tendsto
  have hval : (endSlopes K Y).qo 0 + (endSlopes K Y).qi 0 = 1 := by
    norm_num [endSlopes]
  rw [hval] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact ((qLine_deriv_extreme he hy hb hp (h p hp)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)).symm

/-- The axial extension is justified by the positive polar derivatives on
each slice. With this extension, continuity of ∂ₓq fails at the horizon pole. -/
theorem extreme_corner_obstruction (he : K.b = 1) (hy : ∀ x ∈ labels, (Y x).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L)
    (haxis : ∀ x ∈ labels, 0 < (Y x).pt 0)
    (h : ∀ p ∈ positiveLabels, ControlledLine K Y L 1 1 p) :
    (∀ x ∈ labels, Tendsto (fun p => (Y x).slopeAt (K.betac x) p)
      (𝓝[positiveLabels] 0) (𝓝 (1/2))) ∧
    ¬ ContinuousWithinAt (horizonSlopeDerivative K Y) labels 0 := by
  refine ⟨fun x hx => (hy x hx).slope_limit _ (haxis x hx), ?_⟩
  intro hc
  haveI := positive_at_axis
  have hl := horizon_slope_limit he hy hb (haxis 0 zero_label) (haxis 1 wall_mem) h
  have eq := tendsto_nhds_unique ((hc.mono Ioc_subset_Icc_self).tendsto) hl
  rw [slope_axis_const] at eq
  exact zero_ne_one eq

end Kerr

