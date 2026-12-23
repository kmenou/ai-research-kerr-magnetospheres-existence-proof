import KerrExtraction.RadialPotential

/-!
# First variation of the inverse angle

The slope of the end potential is positive. Divided differences therefore
recover a radial derivative of the angle from the derivative of D, even
if no radial derivative of the flux map was assumed.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {p z : ℝ}

theorem Spin.betac_deriv (K : Spin) (x : ℝ) :
    HasDerivAt K.betac (2 * K.b * x / (K.B x)^2) x := by
  have hd : HasDerivAt (fun u => K.b * u^2) (2 * K.b * x) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).const_mul K.b using 1
    norm_num
    ring
  convert hd.fun_div (K.B_deriv x) (K.B_pos x).ne' using 1
  unfold Spin.B
  ring

theorem polar_deriv_pos (K : Spin) (z : ℝ) {t : ℝ} (ht : t ∈ positiveLabels) :
    0 < 1 / s t - K.betac z := by
  have h : 1 ≤ 1 / s t := (one_le_div (s_pos ht)).mpr (s_le_one t)
  exact sub_pos.mpr ((K.betac_lt_one z).trans_le h)

/-- General calculus lemma for a varying angular potential. -/
theorem inverse_polar_variation {u β : ℝ → ℝ} {d e : ℝ}
    (he : DoubleEnd K z)
    (hu : Tendsto u (𝓝[interior] z) (𝓝 (u z)))
    (ht : u z ∈ positiveLabels) (hn : 1 / s (u z) - β z ≠ 0)
    (hb : HasDerivAt β e z)
    (hd : HasDerivWithinAt (fun x => polarPotential (β x) (u x)) d labels z) :
    HasDerivWithinAt u ((d - e * (1 - u z)) / (1 / s (u z) - β z)) labels z := by
  let f := polarPotential (β z)
  have hf : HasDerivAt f (1 / s (u z) - β z) (u z) := polar_deriv _ ht
  have hx : interior ⊆ labels \ {z} := by
    intro x hx
    refine ⟨Ioo_subset_Icc_self hx, ?_⟩
    rcases he with rfl | ⟨rfl, _⟩
    · exact hx.1.ne'
    · exact hx.2.ne
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ hx)
  have hbs := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hb.hasDerivWithinAt (s := labels))).mono_left (nhdsWithin_mono _ hx)
  have hf' := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hu
  rw [dslope_same, hf.deriv] at hf'
  have hq := (hs.sub (hbs.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hu))).div hf' hn
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Tendsto.mono_left _ he.filter_le
  apply hq.congr'
  filter_upwards [hf'.eventually_ne hn] with x hx'
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field]
  change dslope f (u z) (u x) ≠ 0 at hx'
  rw [div_eq_iff hx']
  have hsub : (u x - u z) * dslope f (u z) (u x) = f (u x) - f (u z) :=
    sub_smul_dslope f (u z) (u x)
  rw [div_mul_eq_mul_div (u x - u z), hsub]
  unfold f polarPotential
  ring

def angleSpeed (K : Spin) (Y : ℝ → Slice) (p : ℝ) :=
  (endSum K Y p - 1 / 2 * (1 - (Y 1).angle p)) /
    (1 / s ((Y 1).angle p) - K.betac 1)

theorem RegularEnds.angle_infinity (h : RegularEnds K Y L)
    (hp : p ∈ positiveLabels) (hc : BandBound K Y L (-1) 0 p) :
    HasDerivWithinAt (fun x => (Y x).angle p) 0 labels 0 := by
  have ht := (h.slices 0 zero_label).angle_positive hp
  have hi := inverse_polar_variation (K := K) (Or.inl rfl)
    (h.infinity.angle_limit zero_label h.slices hp) ht
    (polar_deriv_pos K 0 ht).ne' (K.betac_deriv 0) (h.D_infinity hp hc)
  simpa only [mul_zero, zero_div, zero_mul, sub_zero] using hi

theorem RegularEnds.angle_extreme (h : RegularEnds K Y L)
    (he : K.b = 1) (hp : p ∈ positiveLabels) (hc : BandBound K Y L 1 1 p) :
    HasDerivWithinAt (fun x => (Y x).angle p) (angleSpeed K Y p) labels 1 := by
  have ht := (h.slices 1 wall_mem).angle_positive hp
  have hb : HasDerivAt K.betac (1/2) 1 := by
    convert K.betac_deriv 1 using 1
    rw [Spin.B_one, he]
    norm_num
  exact inverse_polar_variation (K := K) (Or.inr ⟨rfl, he⟩)
    (h.horizon.angle_limit wall_mem h.slices hp) ht
    (polar_deriv_pos K 1 ht).ne' hb (h.D_extreme he hp hc)

end Kerr

