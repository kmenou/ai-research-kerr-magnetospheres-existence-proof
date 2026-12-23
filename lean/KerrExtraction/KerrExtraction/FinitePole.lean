import KerrExtraction.AxisLoad

/-!
# Positive limiting end slopes imply finite Taylor order

An explicit differentiability threshold suffices. If the limiting slope
is v > 0, choose n with 2(n+1)v > 1. Then C^n regularity of the angular
density detects a nonzero coefficient by order n.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.Slice.Regular

variable {Z : Slice} {n : ℕ} {v r c β : ℝ} (h : Z.Regular)
include h

theorem derivative_ratio (hβ : 0 ≤ β) {t : ℝ} (ht : t ∈ positiveLabels)
    (hb : 1 ≤ (2 - t) * (n+1:ℝ) * Z.q β (Z.P t)) :
    t * Z.pt t ≤ (n+1:ℝ) * Z.P t := by
  have hp := h.positive ht
  have hs := s_pos ht
  have hv := h.pt_pos _ ht
  have ha : 0 < 2 - t := by linarith [ht.2]
  rw [Z.q_of_pos β hp, h.slope_formula β hp, h.angle_label (Ioc_subset_Icc_self ht),
    ← mul_div_assoc, le_div_iff₀ (mul_pos hs hv), one_mul] at hb
  have hd : 0 ≤ (2-t) * (n+1:ℝ) * Z.P t :=
    mul_nonneg (mul_nonneg ha.le (by positivity)) hp.1.le
  have hh := mul_le_of_le_one_right hd (sub_le_self _ (mul_nonneg hβ hs.le))
  apply le_of_mul_le_mul_left _ ha
  unfold s at hb hh
  linarith only [hb,hh]

theorem not_flat (hβ : 0 ≤ β)
    (hv : Tendsto (Z.q β) (𝓝[positiveLabels] 0) (𝓝 v)) (hn : 1 < 2 * (n+1:ℝ) * v) :
    ¬ Coeff Z.P (n+1) 0 := by
  haveI := positive_at_axis
  let f := fun t => Z.P t / t^(n+1)
  have hu := tendsto_axis.const_sub 2
  have ht := (hu.mul_const (n+1:ℝ)).mul (hv.comp h.positive_limit)
  rw [sub_zero] at ht
  have hd : ∀ᶠ t in 𝓝[positiveLabels] 0, DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, tendsto_axis.eventually_lt_const zero_lt_one,
      ht.eventually_const_lt hn] with t hm hm' hh
    have hw : HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ) * t^n) t := by
      simpa using (hasDerivAt_id' t).fun_pow (n+1)
    have hf := (h.derivative ⟨hm.1,hm'⟩).fun_div hw (pow_ne_zero _ hm.1.ne')
    have ha := h.derivative_ratio (n := n) hβ hm hh.le
    refine ⟨hf.differentiableAt,?_⟩
    unfold f
    rw [hf.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ha (pow_pos hm.1 n).le]
  have hd' : ∀ᶠ t in 𝓝[positiveLabels] 0,
      DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 ∧ t ∈ positiveLabels := by
    filter_upwards [self_mem_nhdsWithin,hd] with t hm ht
    exact ⟨ht.1,ht.2,hm⟩
  obtain ⟨a,ha,hu⟩ := near_axis hd'
  let b := a / 2
  have hb : b ∈ Ioo (0:ℝ) a := ⟨half_pos ha,half_lt_self ha⟩
  have hm := antitoneOn_of_deriv_nonpos (convex_Ioo (0:ℝ) a) (f := f)
    (fun t ht => (hu t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hu t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hu t (interior_subset ht)).2.1)
  have hp : 0 < f b := div_pos (h.positive (hu _ hb).2.2).1 (pow_pos hb.1 _)
  intro hzero
  apply hp.not_ge
  apply ge_of_tendsto (show Tendsto f _ _ from hzero)
  filter_upwards [self_mem_nhdsWithin, tendsto_axis.eventually_lt_const hb.1] with t ht ht'
  exact hm ⟨ht.1,ht'.trans hb.2⟩ hb ht'.le

theorem pole_order (hβ : 0 ≤ β)
    (hv : Tendsto (Z.q β) (𝓝[positiveLabels] 0) (𝓝 v)) (hn : 1 < 2 * (n+1:ℝ) * v)
    (hr : 0 < r) (hs : ContDiffOn ℝ (n:WithTop ℕ∞) Z.pt (Icc 0 r)) :
    ∃ m ≤ n, ∃ c > 0, Coeff Z.pt m c := by
  haveI := positive_at_axis
  rcases finite_order hr hs with ⟨m,hm,c,hc,he⟩ | hzero
  · refine ⟨m,hm,c,lt_of_le_of_ne ?_ hc.symm,he⟩
    apply ge_of_tendsto (show Tendsto _ _ _ from he)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_pos (h.pt_pos _ ht) (pow_pos ht.1 _)).le
  have hf := h.integrated_order hzero
  rw [zero_div] at hf
  exact False.elim (h.not_flat hβ hv hn hf)

theorem slope_order (β : ℝ) (he : Coeff Z.pt n c) (hc : 0 < c) :
    Tendsto (Z.q β) (𝓝[positiveLabels] 0) (𝓝 (1/(2*(n+1:ℝ)))) := by
  have hp := h.integrated_order he
  have ha := (tendsto_nhdsWithin_iff.mp h.angle_tendsto).1
  have hs := ha.mul (ha.const_sub 2)
  have hv := Tendsto.comp he h.angle_tendsto
  have hf := (((Tendsto.comp hp h.angle_tendsto).mul
    ((hs.const_mul β).const_sub 1)).div ((ha.const_sub 2).mul hv)
      (show (2-0:ℝ)*c ≠ 0 by simpa using mul_ne_zero two_ne_zero hc.ne'))
  rw [show c/(n+1:ℝ)*(1-β*(0*(2-0))) / ((2-0)*c) = 1/(2*(n+1:ℝ)) by field_simp; ring] at hf
  apply hf.congr'
  filter_upwards [self_mem_nhdsWithin] with p hmem
  have ht := h.angle_positive hmem
  have h₀ := ht.1.ne'
  have h₁ : 0 < 2 - Z.angle p := by linarith [ht.2]
  have h₂ := (h.pt_pos _ ht).ne'
  rw [Z.q_of_pos _ hmem, h.slope_formula β hmem]
  simp only [Pi.div_apply, Function.comp_apply, s, h.label_angle (Ioc_subset_Icc_self hmem)]
  rw [pow_succ]
  field_simp

end Kerr.Slice.Regular

