import KerrExtraction.Radial

/-!
# Double zeros of the radial factor

The factor x² A(x) vanishes to second order at null infinity, and at
the horizon precisely when the spin is extremal. Boundedness of the
regular field forces a first radial derivative of q at fixed positive p.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def DoubleEnd (K : Spin) (z : ℝ) := z = 0 ∨ z = 1 ∧ K.b = 1

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε : ℝ}

theorem DoubleEnd.mem (he : DoubleEnd K z) : z ∈ labels := by
  rcases he with rfl | ⟨rfl, _⟩
  · exact zero_label
  · exact wall_mem

theorem DoubleEnd.filter_le (he : DoubleEnd K z) :
    𝓝[labels \ {z}] z ≤ 𝓝[interior] z := by
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  rcases he with rfl | ⟨rfl, _⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with y hy hu
    exact ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), hu⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds zero_lt_one)] with y hy hu
    exact ⟨hu, lt_of_le_of_ne hy.1.2 hy.2⟩

theorem DoubleEnd.factor (he : DoubleEnd K z) :
    Tendsto (fun x => x^2 * K.A x / (x-z)) (𝓝[interior] z) (𝓝 0) := by
  rcases he with rfl | ⟨rfl, hb⟩
  · have hc : Continuous (fun x => x * K.A x) := by unfold Spin.A; fun_prop
    have hh : Tendsto (fun x => x * K.A x) (𝓝[interior] 0) (𝓝 0) := by
      simpa only [zero_mul] using hc.continuousWithinAt (x := 0) (s := interior) |>.tendsto
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn := hx.1.ne'
    rw [sub_zero]
    field_simp
  · have hc : Continuous (fun x : ℝ => x^2 * (x - 1)) := by fun_prop
    have hh : Tendsto (fun x : ℝ => x^2 * (x - 1)) (𝓝[interior] 1) (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        hc.continuousWithinAt (x := 1) (s := interior) |>.tendsto
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Spin.A, hb, one_mul, eq_div_iff (sub_ne_zero.mpr hx.2.ne)]
    ring

/-- Regularity along a single line. The angular derivative can tend to its
trace at any rate. No radial derivative appears in the assumptions. -/
structure ControlledLine (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε z p : ℝ) : Prop where
  velocity : Tendsto (vLine Y p) (𝓝[interior] z) (𝓝 (vLine Y p z))
  bounded : BoundedAtEnd z (chartLine K Y L ε p)

theorem defect_deriv (he : DoubleEnd K z)
    (hy : ∀ x ∈ labels, (Y x).Regular) (hp : p ∈ positiveLabels)
    (hzero : defect K Y L ε p z = 0) (h : ControlledLine K Y L ε z p) :
    HasDerivWithinAt (defect K Y L ε p) 0 labels z := by
  have hv := vLine_pos (hy z he.mem) hp
  have hd := mul_pos (mul_pos K.rPlus_pos (K.B_pos z)) hv
  have hb := (K.B_deriv z).continuousAt.continuousWithinAt (s := interior) |>.tendsto
  have hl := (tendsto_const_nhds (x := -p)).div
    ((tendsto_const_nhds.mul hb).mul h.velocity) hd.ne'
  obtain ⟨C, hc⟩ := h.bounded
  have ht := (bdd_le_mul_tendsto_zero' C hc he.factor).mul hl
  rw [zero_mul] at ht
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Tendsto.mono_left _ he.filter_le
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_field, hzero, sub_zero, Pi.div_apply,
    defect_eq K L ε hx (hy x (Ioo_subset_Icc_self hx)) hp]
  ring

theorem qLine_deriv_of_defect {d : ℝ}
    (h : HasDerivWithinAt (defect K Y L ε p) 0 labels z)
    (hd : HasDerivAt K.radialRate d z) (hn : L.H p ≠ 0) :
    HasDerivWithinAt (qLine K Y p) (-(p * (ε * d)) / L.H p) labels z := by
  have hi := (((hd.hasDerivWithinAt (s := labels)).sub_const (L.Ω p)).const_mul ε).const_mul p
  have hr := (h.sub hi).div_const (L.H p)
  rw [zero_sub] at hr
  have eq : (fun x => (defect K Y L ε p -
      (fun x => p * (ε * (K.radialRate x - L.Ω p)))) x / L.H p) = qLine K Y p := by
    ext x
    simp only [Pi.sub_apply, defect, add_sub_cancel_right, mul_div_cancel_right₀ _ hn]
  rw [eq] at hr
  exact hr

theorem qLine_deriv_infinity (hy : ∀ x ∈ labels, (Y x).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hp : p ∈ positiveLabels)
    (h : ControlledLine K Y L (-1) 0 p) :
    HasDerivWithinAt (qLine K Y p) 0 labels 0 := by
  have hd := defect_deriv (Or.inl rfl) hy hp (defect_outer hb hp) h
  simpa only [mul_zero, neg_zero, zero_div] using
    qLine_deriv_of_defect hd K.radialRate_deriv_zero (hb.current_neg hp).ne

/-- An extremal trace law for all positive flux labels. -/
theorem qLine_deriv_extreme (he : K.b = 1) (hy : ∀ x ∈ labels, (Y x).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hp : p ∈ positiveLabels)
    (h : ControlledLine K Y L 1 1 p) :
    HasDerivWithinAt (qLine K Y p) (qLine K Y p 0 + qLine K Y p 1) labels 1 := by
  have hd := defect_deriv (Or.inr ⟨rfl, he⟩) hy hp (defect_inner hb hp) h
  have hn := (hb.current_neg hp).ne
  have hr := qLine_deriv_of_defect hd (K.radialRate_deriv_extreme he) hn
  rw [one_mul, ← neg_mul, ← (hb.signed p hp).balance, mul_div_cancel_right₀ _ hn] at hr
  exact hr

end Kerr

