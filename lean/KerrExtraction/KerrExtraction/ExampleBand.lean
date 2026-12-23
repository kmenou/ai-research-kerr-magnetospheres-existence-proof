import KerrExtraction.ExampleSmooth

/-!
# Realization of the bounds used in the polar obstruction

The test is valid on compact bands away from the pole. It does not
impose joint smoothness through the extremal horizon pole.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.Example

variable (K : Spin) {x t a p : ℝ}

abbrev strip (a : ℝ) := Icc (1/2:ℝ) 1 ×ˢ Icc a 1

theorem strip_x (hx : x ∈ Icc (1/2:ℝ) 1) : x ∈ labels :=
  ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hx.1, hx.2⟩

theorem strip_t (ha : a ∈ positiveLabels) (ht : t ∈ Icc a 1) : t ∈ positiveLabels :=
  ⟨ha.1.trans_le ht.1, ht.2⟩

theorem bound_quotient (ha : a ∈ positiveLabels) :
    ∃ D, ∀ x ∈ Ico (1/2:ℝ) 1, ∀ t ∈ Icc a 1, |J K x t / (1-K.b*x)| ≤ D := by
  have hcomp : IsCompact (strip a) := isCompact_Icc.prod isCompact_Icc
  by_cases hb : K.b = 1
  · have hc : ContinuousOn (jPrime K) (strip a) :=
      fun u hu => (jPrime_continuous K (strip_x hu.1) (strip_t ha hu.2)).continuousWithinAt
    obtain ⟨D, hd⟩ := hcomp.exists_bound_of_continuousOn hc
    refine ⟨D, ?_⟩
    intro x hx t ht
    have ht' := strip_t ha ht
    have hsub : Icc x 1 ⊆ Icc (1/2:ℝ) 1 := fun _ hz => ⟨hx.1.trans hz.1, hz.2⟩
    have hder : ∀ z ∈ Icc x 1, HasDerivAt (fun z => J K z t) (jPrime K (z,t)) z :=
      fun _ hz => jPrime_deriv K (strip_x (hsub hz)) ht'
    obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope (fun z => J K z t)
      (fun z => jPrime K (z,t)) hx.2
      (fun _ hz => (hder _ hz).continuousAt.continuousWithinAt)
      (fun _ hz => hder _ (Ioo_subset_Icc_self hz))
    have hle := hd (y,t) ⟨hsub (Ioo_subset_Icc_self hy), ht⟩
    rw [Real.norm_eq_abs, ey, double_root K hb ht', zero_sub, neg_div, abs_neg] at hle
    rwa [hb, one_mul]
  · have hlt : K.b < 1 := lt_of_le_of_ne K.b_le_one hb
    have hc : ContinuousOn (fun u : ℝ × ℝ => jPair K u / (1 - K.b*u.1)) (strip a) := by
      rintro ⟨x,t⟩ ⟨hx, ht⟩
      have hn : 1 - K.b*x ≠ 0 :=
        (sub_pos.mpr ((mul_le_of_le_one_right K.b_pos.le hx.2).trans_lt hlt)).ne'
      exact ((joint K (strip_x hx) (strip_t ha ht)).future.continuousAt.div
        (by fun_prop) hn).continuousWithinAt
    obtain ⟨D, hd⟩ := hcomp.exists_bound_of_continuousOn hc
    exact ⟨D, fun x hx t ht => by
      simpa only [Real.norm_eq_abs, jPair] using
        hd (x,t) ⟨Ico_subset_Icc_self hx, ht⟩⟩

theorem fixed_band (a : ℝ) (ha : a ∈ positiveLabels) :
    ∃ C, ∀ᶠ x in 𝓝[interior] 1, ∀ t ∈ Icc a 1,
      |(family K x).chartXT K (loads K) 1 x t| ≤ C := by
  let f : ℝ × ℝ → ℝ := fun u => -K.rPlus * w K (P u.1 u.2) / (u.1^2 * s u.2)
  have hcomp : IsCompact (strip a) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn f (strip a) := by
    rintro ⟨x,t⟩ ⟨hx, ht⟩
    have hx' : 0 < x := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1
    have ht' := strip_t ha ht
    have hw := (w_continuous K).continuousAt.comp
      (joint K (strip_x hx) ht').flux.continuousAt
    exact ((continuousAt_const.mul hw).div (by unfold s; fun_prop)
      (mul_pos (sq_pos_of_pos hx') (s_pos ht')).ne').continuousWithinAt
  obtain ⟨M, hm⟩ := hcomp.exists_bound_of_continuousOn hc
  obtain ⟨D, hd⟩ := bound_quotient K ha
  refine ⟨M * D, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))] with x hx hxl
  intro t ht
  have hh := hm (x,t) ⟨⟨(show 1/2 < x from hxl).le, hx.2.le⟩, ht⟩
  rw [Real.norm_eq_abs] at hh
  rw [field_in K hx (strip_t ha ht), abs_mul]
  exact mul_le_mul hh (hd x ⟨(show 1/2 < x from hxl).le, hx.2⟩ t ht)
    (abs_nonneg _) ((abs_nonneg _).trans hh)

theorem band (p : ℝ) (hp : p ∈ positiveLabels) :
    BandBound K (family K) (loads K) 1 1 p :=
  (regular_ends K).horizon.band_of_fixed wall_mem (regular K) hp (fixed_band K)

theorem controlled (p : ℝ) (hp : p ∈ positiveLabels) :
    ControlledLine K (family K) (loads K) 1 1 p := by
  constructor
  · have ha := (regular_ends K).horizon.angle_limit wall_mem (regular K) hp
    have hx : Tendsto (fun x => x) (𝓝[interior] 1) (𝓝 1) := nhdsWithin_le_nhds
    have ht := (regular K 1 wall_mem).angle_positive hp
    have hprod := hx.prodMk_nhds ha
    have hl := (joint K wall_mem ht).angular.continuousAt.tendsto.comp hprod
    change Tendsto (fun x => v x ((family K x).angle p)) _ (𝓝 (v 1 ((family K 1).angle p)))
    exact hl
  · obtain ⟨C, hc⟩ := band K p hp
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hc] with x hx h'
    have ht := (regular K x (Ioo_subset_Icc_self hx)).angle_positive hp
    exact h' _ ⟨le_rfl, ht.2⟩

theorem axis_pos (x : ℝ) (hx : x ∈ labels) : 0 < (family K x).pt 0 := by
  change 0 < v x 0
  rcases hx.1.eq_or_lt with he | h₀
  · simp [← he]
  rcases hx.2.eq_or_lt with he | h₁
  · simp [he]
  exact v_pos ⟨h₀, h₁⟩ zero_label

theorem example_corner (he : K.a = 1) :
    ¬ ContinuousWithinAt (horizonSlopeDerivative K (family K)) labels 0 ∧
    Tendsto (fun p => horizonAngleDerivative (family K) p / (p * Real.log p))
      (𝓝[positiveLabels] 0) (𝓝 2) ∧
    ¬ DifferentiableWithinAt ℝ (horizonAngleDerivative (family K)) labels 0 := by
  have ha := axis_pos K 0 zero_label
  have hb := axis_pos K 1 wall_mem
  have h := regular_ends K
  refine ⟨(extreme_corner_obstruction (K.b_eq_one_iff.mpr he) h.slices h.signed
    (axis_pos K) (controlled K)).2, ?_,
    (extremal_no_mixed_derivative h he ha hb (band K)).2⟩
  simpa only [family, v_one, div_one] using (extremal_log_law h he ha hb (band K)).2.1

end Kerr.Example

