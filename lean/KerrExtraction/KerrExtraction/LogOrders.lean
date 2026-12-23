import KerrExtraction.PowerOrders

/-!
# A direct logarithmic trace law, including its finite part

One needs only the leading powers of the two fluxes here. The horizon
density in the denominator is evaluated at t, not at the pole.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def rayMate (Y : ℝ → Slice) (t : ℝ) := (Y 0).angle ((Y 1).P t)
def logPair (Y : ℝ → Slice) (t : ℝ) :=
  Real.log (t / (2-t)) + Real.log (rayMate Y t / (2-rayMate Y t))
def relativeFlux (Y : ℝ → Slice) (t : ℝ) := horizonFluxDerivative Y t / (t * (Y 1).pt t)

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {m n : ℕ} {u v t : ℝ}

theorem rayMate_limit (ho : (Y 0).Regular) (hi : (Y 1).Regular) :
    Tendsto (rayMate Y) (𝓝[positiveLabels] 0) (𝓝[positiveLabels] 0) :=
  ho.angle_tendsto.comp hi.positive_limit

theorem order_transfer (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : Coeff (Y 0).P m u) (h₁ : Coeff (Y 1).P n v) (hu : 0 < u) :
    Tendsto (fun t => (rayMate Y t)^m/t^n) (𝓝[positiveLabels] 0) (𝓝 (v/u)) := by
  apply (Tendsto.div h₁ (Tendsto.comp h₀ (rayMate_limit ho hi)) hu.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := hi.positive hx
  simp only [Pi.div_apply, Function.comp_apply, rayMate, ho.label_angle (Ioc_subset_Icc_self hp)]
  have h₁ := hx.1.ne'
  have h₂ := hp.1.ne'
  have h₃ := (ho.angle_positive hp).1.ne'
  field_simp

theorem logPair_finite (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : Coeff (Y 0).P m u) (h₁ : Coeff (Y 1).P n v)
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) :
    Tendsto (fun t => logPair Y t - (1 + (n:ℝ)/m)*Real.log t) (𝓝[positiveLabels] 0)
      (𝓝 (Real.log (v/u) / m - Real.log 4)) := by
  have hz := (tendsto_nhdsWithin_iff.mp (rayMate_limit ho hi)).1
  have hd := ((tendsto_axis.const_sub 2).log (by norm_num)).add
    ((hz.const_sub 2).log (by norm_num))
  have hl := ((order_transfer ho hi h₀ h₁ hu).log (div_pos hv hu).ne').div_const (m:ℝ)
  have h4 : Real.log (4:ℝ) = Real.log (2-0:ℝ) + Real.log (2-0:ℝ) := by
    rw [sub_zero,show (4:ℝ) = 2 * 2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [h4]
  apply (hl.sub hd).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ha : rayMate Y t ∈ positiveLabels := ho.angle_positive (hi.positive ht)
  have hx : 0 < 2-t := by linarith [ht.2]
  have hy : 0 < 2-rayMate Y t := by linarith [ha.2]
  rw [logPair, Real.log_div ht.1.ne' hx.ne', Real.log_div ha.1.ne' hy.ne',
    Real.log_div (pow_ne_zero m ha.1.ne') (pow_ne_zero n ht.1.ne'), Real.log_pow, Real.log_pow]
  have hn : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The simple scalar factor multiplying the angular logs. -/
def rayFactor (t : ℝ) := (2-t) / (2-s t)

theorem rayFactor_limit : Tendsto rayFactor (𝓝[positiveLabels] 0) (𝓝 1) := by
  have h : ContinuousAt rayFactor 0 := by
    unfold rayFactor s
    fun_prop (disch := norm_num)
  simpa [rayFactor,s] using h.continuousWithinAt (s := positiveLabels) |>.tendsto

theorem rayFactor_log :
    Tendsto (fun t => (rayFactor t - 1)*Real.log t) (𝓝[positiveLabels] 0) (𝓝 0) := by
  have hf := (tendsto_axis.const_sub 1).div
    ((tendsto_axis.mul (tendsto_axis.const_sub 2)).const_sub 2) (by norm_num)
  have ht := Real.continuous_mul_log.continuousWithinAt (s := positiveLabels) (x := 0)
    |>.tendsto
  have hh := hf.mul ht
  simp only [zero_mul, mul_zero] at hh
  apply hh.congr
  intro t
  have h : 0 < 2 - s t := by linarith [s_le_one t]
  change (1-t)/(2-s t) * (t * Real.log t) = (rayFactor t - 1)*Real.log t
  unfold rayFactor
  field_simp
  unfold s
  ring

namespace EM.Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem direct_log_law (ha : K.a = 1) (hc : Bands K F 1 1) (ht : t ∈ positiveLabels) :
    relativeFlux Y t = -rayFactor t * logPair Y t := by
  have hi := h.horizon.regular
  have hv := (hi.pt_pos t ht).ne'
  have hn := ht.1.ne'
  have hs := (s_pos ht).ne'
  have hd : 0 < 2-s t := by linarith [s_le_one t]
  have he : 1 / s t - 1 / 2 = (2-s t)/(2*s t) := by field_simp
  rw [relativeFlux, h.flux_speed ha hc ht, angleSpeed, hi.angle_label (Ioc_subset_Icc_self ht),
    endSum, DLine, DLine, Slice.D, Slice.D, Function.comp_apply, Function.comp_apply,
    hi.angle_label (Ioc_subset_Icc_self ht), polarPotential, polarPotential, K.betac_zero,
    K.betac_one, K.b_eq_one_iff.mpr ha, show (1:ℝ)+1=2 by norm_num, he, div_div_eq_mul_div]
  unfold rayFactor logPair rayMate
  field_simp
  unfold s
  ring

theorem direct_log_finite (ha : K.a = 1) (hc : Bands K F 1 1)
    (h₀ : Coeff (Y 0).P m u) (h₁ : Coeff (Y 1).P n v)
    (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) :
    Tendsto (fun t => relativeFlux Y t + (1 + (n:ℝ)/m)*Real.log t) (𝓝[positiveLabels] 0)
      (𝓝 (Real.log 4 - Real.log (v/u) / m)) := by
  have hl := logPair_finite h.infinity.regular h.horizon.regular h₀ h₁ hu hv hm
  have ht := (rayFactor_limit.neg.mul hl).sub (rayFactor_log.const_mul (1+(n:ℝ)/m))
  rw [mul_zero, sub_zero, neg_one_mul, neg_sub] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [h.direct_log_law ha hc ht']
  ring

end EM.Magnetosphere
end Kerr

