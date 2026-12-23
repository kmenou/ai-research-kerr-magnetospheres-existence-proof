import KerrExtraction.PoleBound

/-!
# A differentiable rotation law cannot corotate at the pole

These limits are through positive labels. The definition does not impose
an arbitrary value of the field-line rotation at a degenerate pole.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

structure PolarLoads (L : Loads) (w j : ℝ) : Prop where
  current : Tendsto (fun p => -L.H p / p) (𝓝[positiveLabels] 0) (𝓝 j)
  rotation : ∃ d, Tendsto (fun p => (L.Ω p - w) / p) (𝓝[positiveLabels] 0) (𝓝 d)

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {w j z c : ℝ}

theorem PolarLoads.limit (h : PolarLoads L w j) :
    Tendsto L.Ω (𝓝[positiveLabels] 0) (𝓝 w) := by
  obtain ⟨d,hd⟩ := h.rotation
  have ht := (hd.mul tendsto_axis).add_const w
  rw [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [div_mul_cancel₀ _ hp.1.ne', sub_add_cancel]

/-- Regular differentiable profiles on the closed interval supply the limits. -/
theorem PolarLoads.of_derivatives (h₀ : L.H 0 = 0)
    (hh : HasDerivWithinAt L.H (-j) labels 0) (hω : DifferentiableWithinAt ℝ L.Ω labels 0) :
    PolarLoads L (L.Ω 0) j := by
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp,hp.1.ne'⟩
  have hd := ((hasDerivWithinAt_iff_tendsto_slope.mp hh).mono_left (nhdsWithin_mono _ hs)).neg
  rw [neg_neg] at hd
  refine ⟨hd.congr ?_,_,((hasDerivWithinAt_iff_tendsto_slope.mp
    hω.hasDerivWithinAt).mono_left (nhdsWithin_mono _ hs)).congr ?_⟩
  · intro p
    rw [slope_def_field, h₀, sub_zero, sub_zero, neg_div]
  · intro p
    rw [slope_def_field, sub_zero]

/-- The end potential diverges. Its derivative cannot remain bounded above. -/
theorem unbounded_potential_deriv (K : Spin) (hz : (Y z).Regular) :
    ¬ ∀ᶠ p in 𝓝[positiveLabels] 0, qLine K Y p z / p ≤ c := by
  intro hh
  let f := fun p => DLine K Y z p - c*p
  have hd : ∀ᶠ p in 𝓝[positiveLabels] 0, DifferentiableAt ℝ f p ∧ deriv f p ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_axis.eventually_lt_const zero_lt_one,hh]
      with p hp hp' he
    have hf : HasDerivAt f (qLine K Y p z / p - c*1) p :=
      (DLine_deriv_open K hz ⟨hp.1,hp'⟩).sub ((hasDerivAt_id' p).const_mul c)
    refine ⟨hf.differentiableAt,?_⟩
    rwa [hf.deriv, mul_one, sub_nonpos]
  apply polar_not_atBot hd
  exact ((hz.D_at_axis (K.betac z)).atBot_add (tendsto_axis.const_mul c).neg).congr
    (fun _ => (sub_eq_add_neg _ _).symm)

theorem divergent_ratio (K : Spin) (hz : (Y z).Regular) {g : ℝ → ℝ}
    (hg : Tendsto (fun p => g p / p) (𝓝[positiveLabels] 0) (𝓝 c))
    (hj : Tendsto (fun p => -L.H p / p) (𝓝[positiveLabels] 0) (𝓝 j)) (hn : j ≠ 0)
    (he : ∀ p ∈ positiveLabels, qLine K Y p z * L.H p + p * g p = 0)
    (hm : ∀ p ∈ positiveLabels, L.H p < 0) : False := by
  apply unbounded_potential_deriv K hz (c := c/j + 1)
  filter_upwards [self_mem_nhdsWithin, (hg.div hj hn).eventually_lt_const (lt_add_one _)]
    with p hp ht
  have hh := (hm _ hp).ne
  have hp' := hp.1.ne'
  have h : qLine K Y p z / p = g p / p / (-L.H p / p) := by
    field_simp
    linarith only [he _ hp]
  rw [h]
  exact ht.le

namespace SignedBoundary

variable (h : SignedBoundary K (endSlopes K Y) L)
include h

theorem polar_strict (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (hl : PolarLoads L w j) : 0 < w ∧ w < K.omegaH ∧ K.omegaH ≤ j := by
  haveI := positive_at_axis
  have hj := h.polar_current ho hi hl.current
  have hn := (K.omegaH_pos.trans_le hj).ne'
  have hlo : 0 ≤ w :=
    ge_of_tendsto hl.limit (by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (h.rotation hp).1.le)
  have hhi : w ≤ K.omegaH :=
    le_of_tendsto hl.limit (by
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (h.rotation hp).2.le)
  obtain ⟨d,hd⟩ := hl.rotation
  refine ⟨lt_of_le_of_ne hlo ?_,lt_of_le_of_ne hhi ?_,hj⟩
  · intro he
    rw [← he] at hd
    simp only [sub_zero] at hd
    exact divergent_ratio K ho hd hl.current hn (fun p hp => (h.signed p hp).outgoing)
      (fun _ hp => h.current_neg hp)
  · intro he
    have ht : Tendsto (fun p => (K.omegaH - L.Ω p) / p) (𝓝[positiveLabels] 0) (𝓝 (-d)) := by
      rw [← he]
      exact hd.neg.congr fun p => by rw [← neg_div, neg_sub]
    exact divergent_ratio K hi ht hl.current hn (fun p hp => (h.signed p hp).future)
      (fun _ hp => h.current_neg hp)

theorem polar_slopes (ho : (Y 0).Regular) (hi : (Y 1).Regular) (hl : PolarLoads L w j) :
    Tendsto (endSlopes K Y).qo (𝓝[positiveLabels] 0) (𝓝 (w/j)) ∧
    Tendsto (endSlopes K Y).qi (𝓝[positiveLabels] 0) (𝓝 ((K.omegaH-w)/j)) := by
  have hn := (K.omegaH_pos.trans_le (h.polar_current ho hi hl.current)).ne'
  refine ⟨(hl.limit.div hl.current hn).congr' ?_,
    ((hl.limit.const_sub K.omegaH).div hl.current hn).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hh := (h.current_neg hp).ne
    have hp' := hp.1.ne'
    rw [Pi.div_apply]
    field_simp
    linarith only [(h.signed p hp).outgoing]
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hh := (h.current_neg hp).ne
    have hp' := hp.1.ne'
    rw [Pi.div_apply]
    field_simp
    linarith only [(h.signed p hp).future]

end SignedBoundary
end Kerr

