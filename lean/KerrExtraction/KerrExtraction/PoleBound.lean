import KerrExtraction.FluxGrowth

/-!
# What finite polar load limits must satisfy

The closed-hemisphere C¹ assumption bounds the coefficient of logarithmic
growth of each end potential. This controls the limiting load without any
nonzero-pole assumption on either boundary.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {f : ℝ → ℝ} {K : Spin} {Y : ℝ → Slice} {L : Loads} {c z : ℝ}

theorem near_axis {P : ℝ → Prop} (h : ∀ᶠ p in 𝓝[positiveLabels] 0, P p) :
    ∃ a > 0, ∀ p ∈ Ioo (0:ℝ) a, P p := by
  rw [positiveLabels, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at h
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨a,ha,fun _ hp => hh hp⟩

theorem polar_lower_of_nonpos
    (hd : ∀ᶠ x in 𝓝[positiveLabels] 0, DifferentiableAt ℝ f x ∧ deriv f x ≤ 0) :
    ∃ a > 0, ∀ᶠ x in 𝓝[positiveLabels] 0, f a ≤ f x := by
  obtain ⟨b,hb,hh⟩ := near_axis hd
  have hm := antitoneOn_of_deriv_nonpos (convex_Ioo (0:ℝ) b)
    (f := f) (fun t ht => (hh t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hh t (interior_subset ht)).2)
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_axis.eventually_lt_const (half_pos hb)] with x hx hx'
  exact hm ⟨hx.1,hx'.trans (half_lt_self hb)⟩ ⟨half_pos hb,half_lt_self hb⟩ hx'.le

theorem polar_not_atBot
    (hd : ∀ᶠ x in 𝓝[positiveLabels] 0, DifferentiableAt ℝ f x ∧ deriv f x ≤ 0) :
    ¬ Tendsto f (𝓝[positiveLabels] 0) atBot := by
  haveI := positive_at_axis
  obtain ⟨a,_,ha⟩ := polar_lower_of_nonpos hd
  intro h
  obtain ⟨_,h₁,h₂⟩ := (ha.and (h.eventually (eventually_lt_atBot (f a)))).exists
  exact h₂.not_ge h₁

theorem polar_log_sharp (K : Spin) (hz : (Y z).Regular) :
    ∃ C, ∀ᶠ p in 𝓝[positiveLabels] 0, 1/2 * Real.log p + C ≤ DLine K Y z p := by
  obtain ⟨c,hc,h⟩ := hz.inverse_linear_bound
  refine ⟨1/2 * Real.log (c/2), ?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with p hp hp'
  have ht := hz.angle_positive hp
  have hd : 0 < 2 - (Y z).angle p := by linarith [ht.2]
  have hl : p * (c/2) ≤ (Y z).angle p / (2 - (Y z).angle p) := by
    rw [← mul_div_assoc, mul_comm p]
    exact div_le_div₀ ht.1.le ((le_div_iff₀ hp.1).mp hp') hd
      (sub_le_self _ ht.1.le)
  have hg := Real.log_le_log (mul_pos hp.1 (half_pos hc)) hl
  rw [Real.log_mul hp.1.ne' (half_pos hc).ne'] at hg
  unfold DLine Slice.D
  rw [Function.comp_apply, polarPotential]
  exact (le_of_eq (mul_add _ _ _).symm).trans ((mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_add_of_nonneg_right
      (mul_nonneg (K.betac_nonneg _) (sub_nonneg.mpr ht.2))))

theorem DLine_deriv_open (K : Spin) (hz : (Y z).Regular) {p : ℝ} (hp : p ∈ interior) :
    HasDerivAt (DLine K Y z) (qLine K Y p z / p) p :=
  (DLine_angular K hz (Ioo_subset_Ioc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)

/-- No eventual lower bound for q_o+q_i can exceed one. -/
theorem no_large_slopes (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular) (hc : 1 < c) :
    ¬ ∀ᶠ p in 𝓝[positiveLabels] 0, c ≤ qLine K Y p 0 + qLine K Y p 1 := by
  intro h
  let f := fun p => c * Real.log p - endSum K Y p
  have hf : ∀ᶠ p in 𝓝[positiveLabels] 0, DifferentiableAt ℝ f p ∧ deriv f p ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_axis.eventually_lt_const zero_lt_one, h]
      with p hp h' hl
    have hm : p ∈ interior := ⟨hp.1,h'⟩
    have hd : HasDerivAt f (c*p⁻¹ - (qLine K Y p 0 / p + qLine K Y p 1 / p)) p :=
      ((Real.hasDerivAt_log hp.1.ne').const_mul c).sub
        ((DLine_deriv_open K ho hm).add (DLine_deriv_open K hi hm))
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv, sub_nonpos, ← add_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hl hp.1.le
  apply polar_not_atBot hf
  obtain ⟨A,hA⟩ := polar_log_sharp K ho
  obtain ⟨B,hB⟩ := polar_log_sharp K hi
  apply tendsto_atBot_mono' _ _
    ((log_at_axis.const_mul_atBot (sub_pos.mpr hc)).atBot_add (tendsto_const_nhds (x := -A-B)))
  filter_upwards [hA,hB] with p ha hb
  unfold f endSum
  linarith

/-- In particular, a finite derivative of -H at zero is at least Ω_H. -/
theorem SignedBoundary.polar_current (h : SignedBoundary K (endSlopes K Y) L)
    (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (ht : Tendsto (fun p => -L.H p / p) (𝓝[positiveLabels] 0) (𝓝 c)) :
    K.omegaH ≤ c := by
  by_contra! hh
  let v := (max 0 c + K.omegaH)/2
  have h₁ : max 0 c < K.omegaH := max_lt K.omegaH_pos hh
  have hv : 0 < v := by unfold v; linarith [le_max_left (0:ℝ) c]
  have hv' : c < v := by unfold v; linarith [le_max_right (0:ℝ) c]
  apply no_large_slopes K ho hi (c := K.omegaH/v) ((one_lt_div hv).mpr (by unfold v; linarith))
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const hv'] with p hp hp'
  have hb : (qLine K Y p 0 + qLine K Y p 1) * L.H p = -p*K.omegaH :=
    (h.signed p hp).balance
  have hs : 0 < qLine K Y p 0 + qLine K Y p 1 := add_pos (h.outer_pos p hp) (h.inner_pos p hp)
  rw [div_le_iff₀ hv]
  apply le_of_mul_le_mul_right _ hp.1
  have hg := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp.1).mp hp').le hs.le
  linarith only [hg,hb]

end Kerr

