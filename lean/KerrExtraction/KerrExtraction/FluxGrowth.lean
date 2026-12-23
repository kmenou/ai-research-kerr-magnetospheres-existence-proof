import KerrExtraction.TaylorPole
import KerrExtraction.RayFlux

/-!
# Growth of the fixed-angle horizon derivative

The inner flux density may vanish to any finite order. No order or
nonvanishing condition is needed on the outer flux density.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {Z : Slice} {n : ℕ} {c r z : ℝ}

theorem Slice.Regular.positive_limit (h : Z.Regular) :
    Tendsto Z.P (𝓝[positiveLabels] 0) (𝓝[positiveLabels] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [h.axis] using ((h.continuous 0 zero_label).mono Ioc_subset_Icc_self).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.positive ht

theorem log_weighted (h : Z.Regular) (he : Coeff Z.P n c) (hc : 0 < c) :
    Tendsto (fun t => t * Real.log (Z.P t)) (𝓝[positiveLabels] 0) (𝓝 0) := by
  have hl := Real.continuous_mul_log.continuousWithinAt (s := positiveLabels) (x := 0)
    |>.tendsto
  have ha := (tendsto_axis.mul (Tendsto.log he hc.ne')).add (hl.const_mul (n:ℝ))
  rw [zero_mul, zero_mul, mul_zero, add_zero] at ha
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.log_div (h.positive ht).1.ne' (pow_ne_zero _ ht.1.ne'), Real.log_pow]
  ring

/-- The inverse-angle log at either radial end grows slowly enough when
evaluated on the specified finite-order flux profile. -/
theorem weighted_D (K : Spin) (h : Z.Regular) (hz : (Y z).Regular)
    (he : Coeff Z.P n c) (hc : 0 < c) :
    Tendsto (fun t => t * DLine K Y z (Z.P t)) (𝓝[positiveLabels] 0) (𝓝 0) := by
  have hB := hz.squareMass_pos
  have hl := (log_weighted h he hc).sub (tendsto_axis.mul_const
    (1/2 * Real.log (2 * squareMass (Y z))))
  rw [zero_mul, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hp := h.positive ht
    have hb := mul_le_mul_of_nonneg_left
      (polar_log_bound (K := K) hz hp (le_refl _)) ht.1.le
    rw [Real.log_div (pow_ne_zero _ hp.1.ne') (by positivity), Real.log_pow] at hb
    convert hb using 1
    · norm_num
      ring
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (DLine_nonpos K hz (h.positive ht))

theorem angleSpeed_ray_zero (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (he : Coeff (Y 1).P n c) (hc : 0 < c) :
    Tendsto (fun t => angleSpeed K Y ((Y 1).P t)) (𝓝[positiveLabels] 0) (𝓝 0) := by
  have hl := (weighted_D K hi ho he hc).add (weighted_D K hi hi he hc)
  have hf := hl.sub (tendsto_axis.mul ((tendsto_axis.const_sub 1).const_mul (1/2)))
  have hg := (tendsto_axis.const_sub 2).div
    (((tendsto_axis.mul (tendsto_axis.const_sub 2)).const_mul (K.betac 1)).const_sub 1)
      (by norm_num)
  have hh := hf.mul hg
  rw [zero_mul, zero_add, sub_zero, zero_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hb : 1 / s t - K.betac 1 = (1 - K.betac 1 * s t) / s t := by
    rw [sub_div, mul_div_cancel_right₀ _ (s_pos ht).ne']
  rw [angleSpeed, hi.angle_label (Ioc_subset_Icc_self ht), hb, div_div_eq_mul_div]
  simp only [Pi.div_apply, endSum, s]
  ring

theorem angleSpeed_ray_relative (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular) :
    Tendsto (fun t => angleSpeed K Y ((Y 1).P t) / t) (𝓝[positiveLabels] 0) atBot := by
  apply ((angleSpeed_relative K ho hi).comp hi.positive_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, hi.angle_label (Ioc_subset_Icc_self ht)]

namespace EM.Magnetosphere

variable {F : Tensor} (h : Magnetosphere K Y F)
include h

theorem flux_growth (ha : K.a = 1) (hb : Bands K F 1 1)
    (he : Coeff (Y 1).pt n c) (hc : 0 < c) :
    Coeff (horizonFluxDerivative Y) n 0 ∧
    Tendsto (fun t => horizonFluxDerivative Y t / t^(n+1)) (𝓝[positiveLabels] 0) atTop := by
  have hi := h.horizon.regular
  have ho := h.infinity.regular
  have hz := angleSpeed_ray_zero K ho hi (hi.integrated_order he)
    (div_pos hc (by positivity))
  have hr := angleSpeed_ray_relative K ho hi
  have ht := Tendsto.neg he
  have hf := hz.mul ht
  rw [zero_mul] at hf
  refine ⟨hf.congr' ?_, (hr.atBot_mul_neg (neg_neg_of_pos hc) ht).congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t hmem
    rw [h.flux_speed ha hb hmem]
    ring

theorem order_obstruction (ha : K.a = 1) (hb : Bands K F 1 1)
    (he : Coeff (Y 1).pt n c) (hc : 0 < c) (hr : 0 < r) :
    ¬ ContDiffOn ℝ ((n+1:ℕ):WithTop ℕ∞) (horizonFluxDerivative Y) (Icc 0 r) := by
  obtain ⟨hf,hg⟩ := h.flux_growth ha hb he hc
  exact no_next_order hr hf hg

end EM.Magnetosphere
end Kerr

