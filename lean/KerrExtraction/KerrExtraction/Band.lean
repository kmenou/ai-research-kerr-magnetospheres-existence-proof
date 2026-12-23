import KerrExtraction.Potential

/-!
# Bounds on closed bands separated from the pole

The only new assumption is a uniform bound on the regular chart component
between a chosen positive flux label and the wall, near the end of interest.
The proof uses a one-dimensional mean value theorem in t.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε t : ℝ}

def BandBound (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε z p : ℝ) : Prop :=
  ∃ C, ∀ᶠ x in 𝓝[interior] z, ∀ t ∈ Icc ((Y x).angle p) 1,
    |(Y x).chartXT K L ε x t| ≤ C

theorem SignedBoundary.current_bound (hb : SignedBoundary K (endSlopes K Y) L)
    (hc : ContinuousOn L.H labels) (hp : p ∈ positiveLabels) :
    ∃ C, ∀ u ∈ Icc p 1, |(L.H u)⁻¹| ≤ C := by
  have hs : Icc p 1 ⊆ positiveLabels := fun _ hu => ⟨hp.1.trans_le hu.1, hu.2⟩
  have hH : ContinuousOn (fun u => (L.H u)⁻¹) (Icc p 1) :=
    (hc.mono (hs.trans Ioc_subset_Icc_self)).inv₀
      (fun _ hu => (hb.current_neg (hs hu)).ne)
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn hH

/-- A point on the angular interval realizes the end-potential discrepancy.
The factor p_t cancels before taking any limit. -/
theorem remainderD_mvt (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hz : z ∈ labels)
    (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (hx : x ∈ interior) (hp : p ∈ positiveLabels) :
    ∃ t ∈ Icc ((Y x).angle p) 1, (Y x).P t ∈ Icc p 1 ∧
      remainderD K Y ε z x p / (x^2 * K.A x) =
        (1 - (Y x).angle p) * (Y x).chartXT K L ε x t *
          (L.H ((Y x).P t))⁻¹ / (K.rPlus * K.B x) := by
  have hx' := Ioo_subset_Icc_self hx
  have hm := hy x hx'
  have ht := hm.angle_positive hp
  have ha := hm.label_angle (Ioc_subset_Icc_self hp)
  have h0 := remainderD_wall K hy ε hz hx'
  rcases ht.2.eq_or_lt with he | hl
  · have he' := ha
    rw [he, hm.wall] at he'
    refine ⟨1, ⟨ht.2, le_rfl⟩, ?_, ?_⟩
    · rw [hm.wall]
      exact ⟨hp.2, le_rfl⟩
    · rw [← he', h0, hm.angle_wall]
      simp
  let f := fun y => remainderD K Y ε z x ((Y x).P y)
  let g := fun y => x^2 * K.A x * (-(Y x).chartXT K L ε x y /
    (K.rPlus * K.B x * L.H ((Y x).P y)))
  have hs : Icc ((Y x).angle p) 1 ⊆ positiveLabels :=
    fun _ hu => ⟨ht.1.trans_le hu.1, hu.2⟩
  have hd : ∀ y ∈ Icc ((Y x).angle p) 1, HasDerivWithinAt f (g y) labels y :=
    fun _ hu => remainderD_derivative hy hb hz hz' hx (hs hu)
  have hfc : ContinuousOn f (Icc ((Y x).angle p) 1) := fun _ hu =>
    (hd _ hu).continuousWithinAt.mono (hs.trans Ioc_subset_Icc_self)
  have hg : ∀ y ∈ Ioo ((Y x).angle p) 1, HasDerivAt f (g y) y := fun y hy' =>
    (hd y (Ioo_subset_Icc_self hy')).hasDerivAt
      (Icc_mem_nhds (ht.1.trans hy'.1) hy'.2)
  obtain ⟨u, hu, eq⟩ := exists_hasDerivAt_eq_slope f g hl hfc hg
  have hu' := Ioo_subset_Icc_self hu
  have hm' := Ioc_subset_Icc_self (hs hu')
  have hpu := hm.strictMono.monotoneOn (Ioc_subset_Icc_self ht) hm' hu'.1
  rw [ha] at hpu
  have hp' := hm.positive (hs hu')
  refine ⟨u, hu', ⟨hpu, hp'.2⟩, ?_⟩
  dsimp only [f, g] at eq
  rw [hm.wall, h0, ha, zero_sub, eq_div_iff (sub_pos.mpr hl).ne'] at eq
  have eq' := congrArg Neg.neg eq
  rw [neg_neg] at eq'
  rw [← eq']
  have hh := (hb.current_neg hp').ne
  have hd' := (K.B_pos x).ne'
  have hr := K.rPlus_pos.ne'
  have hx0 := hx.1.ne'
  have hx1 := (K.A_pos hx).ne'
  field_simp

theorem remainderD_bound (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hc : ContinuousOn L.H labels)
    (hz : z ∈ labels) (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (hp : p ∈ positiveLabels) (h : BandBound K Y L ε z p) :
    BoundedAtEnd z (fun x => remainderD K Y ε z x p / (x^2 * K.A x)) := by
  obtain ⟨C, hf⟩ := h
  obtain ⟨M, hh⟩ := hb.current_bound hc hp
  refine ⟨C * M, ?_⟩
  filter_upwards [hf, self_mem_nhdsWithin] with x hf' hx
  obtain ⟨u, hu, hpu, eq⟩ := remainderD_mvt hy hb hz hz' hx hp
  have ha := (hy x (Ioo_subset_Icc_self hx)).angle_mem (Ioc_subset_Icc_self hp)
  have hB : 1 ≤ K.B x := le_add_of_nonneg_right (mul_nonneg K.b_pos.le (sq_nonneg _))
  have hr := one_le_mul_of_one_le_of_one_le K.one_le_rPlus hB
  rw [eq, abs_div, abs_of_pos (mul_pos K.rPlus_pos (K.B_pos x)), abs_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  apply le_trans (div_le_self (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (abs_nonneg _))
    (abs_nonneg _)) hr)
  exact mul_le_mul (le_trans (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha.1))
    (hf' _ hu)) (hh _ hpu) (abs_nonneg _) ((abs_nonneg _).trans (hf' _ hu))

end Kerr

