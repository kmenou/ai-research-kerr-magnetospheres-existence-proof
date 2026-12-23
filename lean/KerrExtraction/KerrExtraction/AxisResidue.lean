import KerrExtraction.Radial

/-!
# Angular limit of the null-chart residue

A positive polar derivative is required at only the chosen end. Bounded
rotation is enough. There need be no limit for Ω as the flux tends to zero.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x z ε t : ℝ}

theorem Slice.Regular.axis_secant {Z : Slice} (h : Z.Regular) :
    Tendsto (fun t => Z.P t / s t) (𝓝[positiveLabels] 0) (𝓝 (Z.pt 0 / 2)) := by
  have hs : positiveLabels ⊆ labels \ {0} :=
    fun _ hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩
  have hd := (hasDerivWithinAt_iff_tendsto_slope.mp (h.angular 0 zero_label)).mono_left
    (nhdsWithin_mono _ hs)
  have ht := hd.div ((tendsto_const_nhds (x := (2:ℝ))).sub
    ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := positiveLabels)))) (by norm_num)
  rw [sub_zero] at ht
  apply ht.congr
  intro u
  rw [Pi.div_apply, slope_def_field, h.axis, sub_zero, sub_zero, div_div, id_eq, s]

/-- Vanishing factor in the product with the field-line rotation. -/
def mismatch (K : Spin) (Y : ℝ → Slice) (x z t : ℝ) : ℝ :=
  K.Z x t * ((Y x).P t / s t) / qLine K Y ((Y x).P t) z - K.B x * (Y x).pt t

theorem mismatch_zero (K : Spin) (hx : (Y x).Regular) (hz : (Y z).Regular)
    (hp : 0 < (Y z).pt 0) :
    Tendsto (mismatch K Y x z) (𝓝[positiveLabels] 0) (𝓝 0) := by
  have hq := (hz.q_continuous (K.betac z) hp).comp hx.continuous hx.maps
  have hq' := ((hq _ zero_label).mono Ioc_subset_Icc_self).tendsto
  rw [Function.comp_apply, hx.axis, Slice.q_axis] at hq'
  have hZ : Continuous (K.Z x) := by unfold Spin.Z s; fun_prop
  have hh := (hZ.continuousWithinAt (x := 0) (s := positiveLabels)).tendsto
  rw [show K.Z x 0 = K.B x by simp [Spin.Z, s]] at hh
  have hc := ((hx.continuous_pt _ zero_label).mono Ioc_subset_Icc_self).tendsto
  have ht := (((hh.mul hx.axis_secant).div hq' (by norm_num))).sub (hc.const_mul (K.B x))
  rw [show K.B x * ((Y x).pt 0 / 2) / (1 / 2) - K.B x * (Y x).pt 0 = 0 by ring] at ht
  exact ht

theorem chart_polar_identity (hx : x ∈ interior) (ht : t ∈ positiveLabels)
    (hy : (Y x).Regular) (hz : (Y z).Regular)
    (hd : defect K Y L ε ((Y x).P t) z = 0) :
    (Y x).chartXT K L ε x t * (x^2 * K.A x) =
      -K.rPlus * ε * ((K.spinTerm x - K.radialRate z * K.B x) * (Y x).pt t -
        (K.radialRate z - L.Ω ((Y x).P t)) * mismatch K Y x z t) := by
  have hs := (s_pos ht).ne'
  have hq : qLine K Y ((Y x).P t) z ≠ 0 :=
    (hz.q_pos (K.betac_nonneg _) (K.betac_lt_one _) (Ioc_subset_Icc_self (hy.positive ht))).ne'
  have hid : (Y x).chartXT K L ε x t * (x^2 * K.A x) =
      -K.rPlus * K.residue ε x t ((Y x).pt t)
        (L.Ω ((Y x).P t)) (L.H ((Y x).P t)) / s t := by
    rw [eq_div_iff hs, mul_assoc]
    exact K.cleared hx ht ε _ _ _ _
  rw [hid]
  unfold Spin.residue mismatch
  unfold defect at hd
  field_simp
  linear_combination -K.rPlus * K.Z x t * hd

theorem chart_polar_limit (hx : x ∈ interior) (hy : (Y x).Regular) (hz : (Y z).Regular)
    (hp : 0 < (Y z).pt 0) (hb : SignedBoundary K (endSlopes K Y) L)
    (hd : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0) :
    Tendsto (fun t => (Y x).chartXT K L ε x t * (x^2 * K.A x)) (𝓝[positiveLabels] 0)
      (𝓝 (-K.rPlus * ε * ((K.spinTerm x - K.radialRate z * K.B x) * (Y x).pt 0))) := by
  let f := fun t => K.radialRate z - L.Ω ((Y x).P t)
  have hlo : ∀ᶠ t in 𝓝[positiveLabels] 0, K.radialRate z - K.omegaH ≤ f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_le_sub_left (hb.rotation (hy.positive ht)).2.le _
  have hhi : ∀ᶠ t in 𝓝[positiveLabels] 0, f t ≤ K.radialRate z := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_le_self _ (hb.rotation (hy.positive ht)).1.le
  have hg := bdd_le_mul_tendsto_zero hlo hhi (mismatch_zero K hy hz hp)
  have hv := ((hy.continuous_pt _ zero_label).mono Ioc_subset_Icc_self).tendsto
  have hu := (((hv.const_mul (K.spinTerm x - K.radialRate z * K.B x)).sub hg)).const_mul
    (-K.rPlus * ε)
  rw [sub_zero] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (chart_polar_identity hx ht hy hz (hd _ (hy.positive ht))).symm

end Kerr

