import KerrExtraction.FieldCorner

/-!
# Uniform first variation on a closed band of labels

The moving label can vary arbitrarily near the end, provided it stays
a positive distance from the axis. This allows differentiation at fixed
angle with no bound on angular derivatives in a neighborhood of the end.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {z ε x t : ℝ}

theorem moving_remainder_flat (he : DoubleEnd K z)
    (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hc : ContinuousOn L.H labels)
    (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (h : ∀ p ∈ positiveLabels, BandBound K Y L ε z p)
    {g : ℝ → ℝ} {p : ℝ} (hp : p ∈ positiveLabels)
    (hg : ∀ᶠ x in 𝓝[interior] z, g x ∈ Icc p 1) :
    HasDerivWithinAt (fun x => remainderD K Y ε z x (g x)) 0 labels z := by
  obtain ⟨C,hC⟩ := h p hp
  obtain ⟨M,hM⟩ := hb.current_bound hc hp
  have hw : ∀ᶠ x in 𝓝[interior] z, |remainderD K Y ε z x (g x) / (x^2 * K.A x)| ≤ C * M := by
    filter_upwards [hC,hg,self_mem_nhdsWithin] with x hf hq hx
    have hq' : g x ∈ positiveLabels := ⟨hp.1.trans_le hq.1, hq.2⟩
    obtain ⟨u,hu,hpu,eq⟩ := remainderD_mvt hy hb he.mem hz' hx hq'
    have hr := hy x (Ioo_subset_Icc_self hx)
    have ha := hr.angle_mem (Ioc_subset_Icc_self hq')
    have hp' := Ioc_subset_Icc_self hp
    have hle : (Y x).angle p ≤ (Y x).angle (g x) := by
      apply (hr.strictMono.le_iff_le (hr.angle_mem hp') ha).mp
      rw [hr.label_angle hp', hr.label_angle (Ioc_subset_Icc_self hq')]
      exact hq.1
    have ht := hf u ⟨hle.trans hu.1, hu.2⟩
    have hv := hM _ ⟨hq.1.trans hpu.1, hpu.2⟩
    have hB : 1 ≤ K.B x := le_add_of_nonneg_right (mul_nonneg K.b_pos.le (sq_nonneg _))
    have hR := one_le_mul_of_one_le_of_one_le K.one_le_rPlus hB
    rw [eq, abs_div, abs_of_pos (mul_pos K.rPlus_pos (K.B_pos x)), abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ha.2)]
    apply le_trans (div_le_self (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (abs_nonneg _))
      (abs_nonneg _)) hR)
    exact mul_le_mul (le_trans (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha.1))
      ht) hv (abs_nonneg _) ((abs_nonneg _).trans ht)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Tendsto.mono_left _ he.filter_le
  apply (bdd_le_mul_tendsto_zero' _ hw he.factor).congr'
  filter_upwards [self_mem_nhdsWithin] with y hu
  rw [slope_def_field, remainderD_base, sub_zero, ← mul_div_assoc,
    div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hu.1) (K.A_pos hu)).ne']

theorem DoubleEnd.interior_subset (he : DoubleEnd K z) : interior ⊆ labels \ {z} := by
  intro x hx
  refine ⟨Ioo_subset_Icc_self hx, ?_⟩
  rcases he with rfl | ⟨rfl, _⟩
  · exact hx.1.ne'
  · exact hx.2.ne

/-- A product rule in which the second factor only needs a limit. -/
theorem DoubleEnd.zero_product (he : DoubleEnd K z)
    {f g : ℝ → ℝ} {d : ℝ} (h0 : f z = 0) (hd : HasDerivAt f d z)
    (hg : Tendsto g (𝓝[interior] z) (𝓝 (g z))) :
    HasDerivWithinAt (fun x => f x * g x) (d * g z) labels z := by
  have hh := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.hasDerivWithinAt (s := labels))).mono_left (nhdsWithin_mono _ he.interior_subset)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Tendsto.mono_left _ he.filter_le
  apply (hh.mul hg).congr
  intro x
  simp only [slope_def_field, h0, zero_mul, sub_zero, div_mul_eq_mul_div]

theorem moving_potential (he : DoubleEnd K z)
    (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hc : ContinuousOn L.H labels)
    (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (h : ∀ p ∈ positiveLabels, BandBound K Y L ε z p)
    (ht : t ∈ positiveLabels) (hg : Tendsto (fun x => (Y x).P t)
      (𝓝[interior] z) (𝓝 ((Y z).P t))) {d e : ℝ}
    (hd : HasDerivAt K.radialRate d z) (hβ : HasDerivAt K.betac e z) :
    HasDerivWithinAt (fun x => DLine K Y z ((Y x).P t))
      (e * (1-t) - ε*d/K.omegaH * endSum K Y ((Y z).P t)) labels z := by
  let g := fun x => (Y x).P t
  have hp := (hy _ he.mem).positive ht
  have hg' : Tendsto g (𝓝[interior] z) (𝓝[labels] (g z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hy x (Ioo_subset_Icc_self hx)).maps (Ioc_subset_Icc_self ht)
  have hh : ∀ᶠ x in 𝓝[interior] z, g x ∈ Icc (g z / 2) 1 := by
    filter_upwards [hg.eventually_const_lt (half_lt_self hp.1), self_mem_nhdsWithin] with x hm hx
    exact ⟨hm.le, ((hy _ (Ioo_subset_Icc_self hx)).positive ht).2⟩
  have hf := moving_remainder_flat he hy hb hc hz' h
    ⟨half_pos hp.1, (half_lt_self hp.1).le.trans hp.2⟩ hh
  have hu := (((DLine_angular K (hy 0 zero_label) hp).add
    (DLine_angular K (hy 1 wall_mem) hp)).continuousWithinAt.tendsto).comp hg'
  have hd' : HasDerivAt (shiftFactor K ε z) (ε*d/K.omegaH) z :=
    ((hd.sub_const (K.radialRate z)).const_mul ε).div_const _
  have hw := he.zero_product (by simp [shiftFactor]) hd' hu
  have ht' : HasDerivWithinAt (fun x => polarPotential (K.betac x) t)
      (e*(1-t)) labels z := ((hβ.mul_const _).const_add _).hasDerivWithinAt
  have hv := (ht'.sub hw).sub hf
  rw [sub_zero] at hv
  apply hv.congr_of_mem _ he.mem
  intro x hx
  have hh' : DLine K Y x (g x) = polarPotential (K.betac x) t := by
    simp only [g, DLine, Slice.D, Function.comp_apply,
      (hy x hx).angle_label (Ioc_subset_Icc_self ht)]
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, remainderD, hh', g, endSum]
  ring

end Kerr

