import KerrExtraction.Band
import KerrExtraction.MovingAngle

/-!
# Derivatives of the inverse angular potential

A mean value estimate on the band permits this calculation even when
pointwise radial derivative limits cannot be integrated term by term.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε : ℝ}

theorem remainderD_flat (he : DoubleEnd K z)
    (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hc : ContinuousOn L.H labels)
    (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (hp : p ∈ positiveLabels) (h : BandBound K Y L ε z p) :
    HasDerivWithinAt (fun x => remainderD K Y ε z x p) 0 labels z := by
  obtain ⟨C, hC⟩ := remainderD_bound hy hb hc he.mem hz' hp h
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Tendsto.mono_left _ he.filter_le
  apply (bdd_le_mul_tendsto_zero' C hC he.factor).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy'
  rw [slope_def_field, remainderD_base, sub_zero, ← mul_div_assoc,
    div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hy'.1) (K.A_pos hy')).ne']

theorem DLine_deriv {d : ℝ}
    (h : HasDerivWithinAt (fun x => remainderD K Y ε z x p) 0 labels z)
    (hd : HasDerivAt K.radialRate d z) :
    HasDerivWithinAt (fun x => DLine K Y x p)
      ((ε * d / K.omegaH) * endSum K Y p) labels z := by
  have hs : HasDerivAt (shiftFactor K ε z) (ε*d/K.omegaH) z :=
    ((hd.sub_const (K.radialRate z)).const_mul ε).div_const _
  have hi := (h.add (hs.mul_const (endSum K Y p)).hasDerivWithinAt).add_const (DLine K Y z p)
  rw [zero_add] at hi
  simpa only [Pi.add_apply, remainderD, sub_add_cancel] using hi

theorem RegularEnds.D_infinity (h : RegularEnds K Y L)
    (hp : p ∈ positiveLabels) (hc : BandBound K Y L (-1) 0 p) :
    HasDerivWithinAt (fun x => DLine K Y x p) 0 labels 0 := by
  have hd := remainderD_flat (Or.inl rfl) h.slices h.signed h.loads.2
    (fun _ hu => defect_outer h.signed hu) hp hc
  simpa only [mul_zero, zero_div, zero_mul] using DLine_deriv hd K.radialRate_deriv_zero

/-- ∂ₓ D(1,p) = D(0,p) + D(1,p). The wall condition fixes the additive constant. -/
theorem RegularEnds.D_extreme (h : RegularEnds K Y L) (he : K.b = 1)
    (hp : p ∈ positiveLabels) (hc : BandBound K Y L 1 1 p) :
    HasDerivWithinAt (fun x => DLine K Y x p) (endSum K Y p) labels 1 := by
  have hd := remainderD_flat (Or.inr ⟨rfl, he⟩) h.slices h.signed h.loads.2
    (fun _ hu => defect_inner h.signed hu) hp hc
  simpa only [one_mul, div_self K.omegaH_pos.ne'] using
    DLine_deriv hd (K.radialRate_deriv_extreme he)

/-- Convergence of the flux on fixed rays implies convergence of the inverse
angle. No uniform angular convergence hypothesis is required. -/
theorem RayEnd.angle_limit (h : RayEnd K Y L ε z) (hz : z ∈ labels)
    (hy : ∀ x ∈ labels, (Y x).Regular) (hp : p ∈ positiveLabels) :
    Tendsto (fun x => (Y x).angle p) (𝓝[interior] z) (𝓝 ((Y z).angle p)) := by
  apply angle_limit_of_flux (hy z hz) _ h.flux hp
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hy x (Ioo_subset_Icc_self hx)

/-- Uniform control on fixed angular bands implies the moving band bound. -/
theorem RayEnd.band_of_fixed (h : RayEnd K Y L ε z) (hz : z ∈ labels)
    (hy : ∀ x ∈ labels, (Y x).Regular) (hp : p ∈ positiveLabels)
    (hc : ∀ a ∈ positiveLabels, ∃ C, ∀ᶠ x in 𝓝[interior] z,
      ∀ t ∈ Icc a 1, |(Y x).chartXT K L ε x t| ≤ C) :
    BandBound K Y L ε z p := by
  have ht := (hy z hz).angle_positive hp
  have ha := half_lt_self ht.1
  obtain ⟨C, hf⟩ := hc _ ⟨half_pos ht.1, ha.le.trans ht.2⟩
  refine ⟨C, ?_⟩
  filter_upwards [hf, (h.angle_limit hz hy hp).eventually_const_lt ha] with x hx h'
  exact fun _ hu => hx _ ⟨h'.le.trans hu.1, hu.2⟩

end Kerr

