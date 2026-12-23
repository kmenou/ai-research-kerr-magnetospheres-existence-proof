import KerrExtraction.ExampleAlgebra

/-!
# End regularity of the boundary test

The simple root, double root, and null-infinity limits are checked separately.
All limits here are for fixed t > 0.
-/

noncomputable section

open Set Topology Filter

namespace Kerr.Example

variable (K : Spin) {x t : ℝ}

structure Radial (K : Spin) (x t : ℝ) : Prop where
  flux : DifferentiableAt ℝ (fun z => P z t) x
  angular : DifferentiableAt ℝ (fun z => v z t) x
  future : DifferentiableAt ℝ (fun z => J K z t) x
  outgoing : DifferentiableAt ℝ (fun z => N K z t) x

theorem radial (hx : x ∈ labels) (ht : t ∈ positiveLabels) : Radial K x t := by
  have ht' := Ioc_subset_Icc_self ht
  have hb := bot_pos_at_end hx ht
  have hn := top_pos hx ht'
  have hd := (den_pos hx ht' hb).ne'
  have hf : DifferentiableAt ℝ (fun z => top z t) x := by unfold top; fun_prop
  have hg : DifferentiableAt ℝ (fun z => bot z t) x := by unfold bot; fun_prop
  have hl : DifferentiableAt ℝ (fun z => logR z t) x :=
    (hf.div hg hb.ne').log (div_pos hn hb).ne'
  have hh : DifferentiableAt ℝ (fun z => h z t) x := by unfold h; fun_prop
  have hht : DifferentiableAt ℝ (fun z => hT z t) x := by
    unfold hT
    fun_prop (disch := first | exact hb.ne' | exact hn.ne')
  have hk : DifferentiableAt ℝ k x := by unfold k; fun_prop
  have he : DifferentiableAt ℝ (fun z => den z t) x := by unfold den; fun_prop
  have ha : DifferentiableAt ℝ (fun z => G z t) x := by
    unfold G
    fun_prop (disch := exact hd)
  have hd2 := pow_ne_zero 2 hd
  have hw : DifferentiableAt ℝ (fun z => W z t) x := by
    unfold W
    fun_prop (disch := exact hd2)
  have hu : DifferentiableAt ℝ (fun z => U z t) x := by unfold U; fun_prop
  have hv : DifferentiableAt ℝ (fun z => v z t) x := by
    unfold v
    fun_prop (disch := exact hd2)
  have hz : DifferentiableAt ℝ (fun z => K.Z z t) x := by unfold Spin.Z Spin.B; fun_prop
  have hc : DifferentiableAt ℝ (fun z => C K z t) x := by unfold C; fun_prop
  refine ⟨differentiableAt_const _ |>.div he hd, hv, ?_, ?_⟩
  · unfold J M
    fun_prop
  · unfold N
    fun_prop

theorem den_ext (hx : x ∈ interior) (ht : t ∈ positiveLabels) : den x t ≠ 0 :=
  (den_pos (Ioo_subset_Icc_self hx) (Ioc_subset_Icc_self ht)
    (bot_pos_at_end (Ioo_subset_Icc_self hx) ht)).ne'

theorem field_out (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    (family K x).chartXT K (loads K) (-1) x t =
      -K.rPlus * w K (P x t) * N K x t / (K.A x * s t) := by
  have hr := K.cleared hx ht (-1) ((family K x).pr t) (v x t)
    ((loads K).Ω (P x t)) ((loads K).H (P x t))
  rw [outgoing_factor K (den_ext hx ht)] at hr
  have hx0 := hx.1.ne'
  have hs := (s_pos ht).ne'
  have ha := (K.A_pos hx).ne'
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) ha) hs)
  unfold Slice.chartXT Slice.F
  change pull _ (K.field _ t ((family K x).pr t) (v x t)
    ((loads K).Ω (P x t)) ((loads K).H (P x t))) 1 2 * _ = _
  rw [hr]
  field_simp

theorem field_in (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    (family K x).chartXT K (loads K) 1 x t =
      (-K.rPlus * w K (P x t) / (x^2 * s t)) * (J K x t / (1 - K.b*x)) := by
  have hr := K.cleared hx ht 1 ((family K x).pr t) (v x t)
    ((loads K).Ω (P x t)) ((loads K).H (P x t))
  rw [future_factor K (den_ext hx ht)] at hr
  have hx0 := hx.1.ne'
  have hs := (s_pos ht).ne'
  have ha := (K.A_pos hx).ne'
  have hd : 1 - K.b*x ≠ 0 := right_ne_zero_of_mul ha
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) ha) hs)
  unfold Slice.chartXT Slice.F
  change pull _ (K.field _ t ((family K x).pr t) (v x t)
    ((loads K).Ω (P x t)) ((loads K).H (P x t))) 1 2 * _ = _
  rw [hr]
  unfold Spin.A
  have hd' : 1 - x*K.b ≠ 0 := by rw [mul_comm x]; exact hd
  field_simp [hd']


theorem quotient_limit (ht : t ∈ positiveLabels) :
    ∃ a, Tendsto (fun x => J K x t / (1 - K.b*x)) (𝓝[interior] 1) (𝓝 a) := by
  have hj := (radial K wall_mem ht).future
  by_cases he : K.b = 1
  · refine ⟨-deriv (fun x => J K x t) 1, ?_⟩
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hj.hasDerivAt.hasDerivWithinAt (s := labels))
    have hs : interior ⊆ labels \ {1} := fun _ hx => ⟨Ioo_subset_Icc_self hx, hx.2.ne⟩
    apply (hd.mono_left (nhdsWithin_mono _ hs)).neg.congr
    intro x
    rw [slope_def_field, double_root K he ht, sub_zero, he, one_mul,
      ← div_neg_eq_neg_div, neg_sub]
  · have hd : 1 - K.b * 1 ≠ 0 := by rw [mul_one]; exact sub_ne_zero.mpr (Ne.symm he)
    exact ⟨_, (hj.continuousAt.div (by fun_prop :
      ContinuousAt (fun x => 1 - K.b*x) 1) hd).continuousWithinAt⟩

theorem incoming (ht : t ∈ positiveLabels) :
    ∃ a, Tendsto (fun x => (family K x).chartXT K (loads K) 1 x t)
      (𝓝[interior] 1) (𝓝 a) := by
  obtain ⟨a, ha⟩ := quotient_limit K ht
  have hw := (w_continuous K).continuousAt.comp (radial K wall_mem ht).flux.continuousAt
  have hd : (1 : ℝ)^2 * s t ≠ 0 := by simpa using (s_pos ht).ne'
  have hf : ContinuousAt (fun x => -K.rPlus * w K (P x t) / (x^2 * s t)) 1 :=
    (continuousAt_const.mul hw).div (by fun_prop) hd
  refine ⟨_, (hf.continuousWithinAt.tendsto.mul ha).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (field_in K hx ht).symm

theorem outgoing (ht : t ∈ positiveLabels) :
    ∃ a, Tendsto (fun x => (family K x).chartXT K (loads K) (-1) x t)
      (𝓝[interior] 0) (𝓝 a) := by
  have hw := (w_continuous K).continuousAt.comp (radial K zero_label ht).flux.continuousAt
  have hd : K.A 0 * s t ≠ 0 := by simpa using (s_pos ht).ne'
  have hf : ContinuousAt (fun x => -K.rPlus * w K (P x t) * N K x t / (K.A x * s t)) 0 :=
    ((continuousAt_const.mul hw).mul (radial K zero_label ht).outgoing.continuousAt).div
      (by unfold Spin.A; fun_prop) hd
  refine ⟨_, hf.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (field_out K hx ht).symm

theorem regular_ends : RegularEnds K (family K) (loads K) where
  slices := regular K
  loads := loads_continuous K
  infinity := {
    flux := fun _ ht => (radial K zero_label ht).flux.continuousAt.continuousWithinAt
    angular := fun _ ht => (radial K zero_label ht).angular.continuousAt.continuousWithinAt
    bounded := fun _ ht => bounded_of_limit (outgoing K ht).choose_spec
  }
  horizon := {
    flux := fun _ ht => (radial K wall_mem ht).flux.continuousAt.continuousWithinAt
    angular := fun _ ht => (radial K wall_mem ht).angular.continuousAt.continuousWithinAt
    bounded := fun _ ht => bounded_of_limit (incoming K ht).choose_spec
  }

/-- Non-vacuity for every allowed spin, including spin one.
This is an existence result for the test hypotheses, without the bulk PDE. -/
theorem boundary_witness : ∃ (Y : ℝ → Slice) (L : Loads), RegularEnds K Y L ∧
    (∀ t, (Y 0).P t = t ∧ (Y 1).P t = t) ∧ 0 < L.powerN :=
  ⟨family K, loads K, regular_ends K, fun t => ⟨P_zero t, P_one t⟩,
    (regular_ends K).signed.powerN_pos (loads_continuous K)⟩

end Kerr.Example

