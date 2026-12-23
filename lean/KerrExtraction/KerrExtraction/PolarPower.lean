import KerrExtraction.MaxwellPower
import Mathlib.Analysis.Calculus.LHopital

/-!
# Outward power in shrinking caps

The estimates are in the normalized magnetic flux p. In particular the first
nonzero coefficient is independent of the polar densities when both are
positive. Limits do not depend on an assigned value of Ω at the pole.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {q : Slopes} {L : Loads} {u v : ℝ}

theorem deriv_from_axis_limit {f : ℝ → ℝ} (h : f 0 = 0)
    (ht : Tendsto (fun p => f p / p) (𝓝[positiveLabels] 0) (𝓝 u)) :
    HasDerivWithinAt f u labels 0 := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have he : labels \ {(0:ℝ)} = positiveLabels := by
    ext p
    exact ⟨fun hp => ⟨lt_of_le_of_ne hp.1.1 (Ne.symm hp.2), hp.1.2⟩,
      fun hp => ⟨Ioc_subset_Icc_self hp, hp.1.ne'⟩⟩
  rw [he]
  exact ht.congr fun p => by rw [slope_def_field, h, sub_zero, sub_zero]

theorem quadratic_cap {f : ℝ → ℝ} (h : ContinuousOn f labels)
    (ht : Tendsto (fun p => f p / p) (𝓝[positiveLabels] 0) (𝓝 u)) :
    Tendsto (fun p => cumulative f p / p^2) (𝓝[positiveLabels] 0) (𝓝 (u/2)) := by
  have hd (p : ℝ) (hp : p ∈ interior) : HasDerivAt (cumulative f) (f p) p :=
    (cumulative_hasDerivWithinAt h (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
  have hg (p : ℝ) (_ : p ∈ interior) :
      HasDerivAt (fun p : ℝ => p^2) (2*p) p := by
    simpa using (hasDerivAt_id' p).fun_pow 2
  have hf : ContinuousOn (cumulative f) labels :=
    fun _ hp => (cumulative_hasDerivWithinAt h hp).continuousWithinAt
  rw [positiveLabels, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at ht ⊢
  refine HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one hd hg
    (hf.mono Ico_subset_Icc_self) (by fun_prop)
    (fun _ hp => (mul_pos zero_lt_two hp.1).ne') (cumulative_zero f) (by norm_num) ?_
  exact (ht.div_const 2).congr fun p => by rw [div_div, mul_comm p]

theorem SignedBoundary.polar_rates (h : SignedBoundary K q L)
    (ho : Tendsto q.qo (𝓝[positiveLabels] 0) (𝓝 u))
    (hi : Tendsto q.qi (𝓝[positiveLabels] 0) (𝓝 v)) (hs : u + v ≠ 0) :
    Tendsto L.Ω (𝓝[positiveLabels] 0) (𝓝 (K.omegaH*u/(u+v))) ∧
    Tendsto (fun p => L.H p / p) (𝓝[positiveLabels] 0) (𝓝 (-K.omegaH/(u+v))) ∧
    Tendsto (fun p => L.energy p / p) (𝓝[positiveLabels] 0)
      (𝓝 (Real.pi*K.b*u/(2*(u+v)^2))) := by
  have hsum := ho.add hi
  refine ⟨((ho.const_mul K.omegaH).div hsum hs).congr' ?_,
    ((tendsto_const_nhds (x := -K.omegaH)).div hsum hs).congr' ?_,
    ((ho.const_mul (Real.pi*K.b)).div ((hsum.pow 2).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hs))).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hr := h.rotation_ratio hp
    rw [Pi.div_apply, mul_div_assoc, ← hr, mul_div_cancel₀ _ K.omegaH_pos.ne']
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hb := (h.signed p hp).balance
    have hq := (add_pos (h.outer_pos p hp) (h.inner_pos p hp)).ne'
    rw [Pi.div_apply, div_eq_div_iff hq hp.1.ne', mul_comm (L.H p), hb]
    ring
  · filter_upwards [self_mem_nhdsWithin] with p hp
    rw [Pi.div_apply, h.energy_eq hp, slopeDensity, div_right_comm, mul_right_comm _ p,
      mul_div_cancel_right₀ _ hp.1.ne']

namespace EM.Magnetosphere

variable {Y : ℝ → Slice} {F : Tensor} {x : ℝ} (h : Magnetosphere K Y F)
include h

theorem polar_power (hx : x ∈ interior)
    (ho : Tendsto (endSlopes K Y).qo (𝓝[positiveLabels] 0) (𝓝 u))
    (hi : Tendsto (endSlopes K Y).qi (𝓝[positiveLabels] 0) (𝓝 v)) (hs : u+v ≠ 0) :
    let L := loads K Y F
    Tendsto L.Ω (𝓝[positiveLabels] 0) (𝓝 (K.omegaH*u/(u+v))) ∧
    HasDerivWithinAt L.H (-K.omegaH/(u+v)) labels 0 ∧
    HasDerivWithinAt L.energy (Real.pi*K.b*u/(2*(u+v)^2)) labels 0 ∧
    Tendsto (fun p => capPower K Y F x p / p^2) (𝓝[positiveLabels] 0)
      (𝓝 (Real.pi*K.b*u/(4*(u+v)^2))) := by
  obtain ⟨hω,hH,hP⟩ := h.signed.polar_rates ho hi hs
  refine ⟨hω, deriv_from_axis_limit h.current_axis hH, deriv_from_axis_limit
    (Loads.energy_axis _ h.current_axis) hP, ?_⟩
  have ht := quadratic_cap h.continuous_energy hP
  rw [div_div, show 2*(u+v)^2*2 = 4*(u+v)^2 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [h.cap_eq hx (Ioc_subset_Icc_self hp)]
  rfl

theorem small_cap (hx : x ∈ interior) (ho : 0 < (Y 0).pt 0) (hi : 0 < (Y 1).pt 0) :
    let L := loads K Y F
    Tendsto L.Ω (𝓝[positiveLabels] 0) (𝓝 (K.omegaH/2)) ∧
    HasDerivWithinAt L.H (-K.omegaH) labels 0 ∧
    HasDerivWithinAt L.energy (Real.pi*K.b/4) labels 0 ∧
    Tendsto (fun p => capPower K Y F x p / p^2) (𝓝[positiveLabels] 0)
      (𝓝 (Real.pi*K.b/8)) := by
  have hq := endSlopes_regular K h.infinity.regular h.horizon.regular ho hi
  have h₀ := ((hq.outer _ zero_label).mono Ioc_subset_Icc_self).tendsto
  have h₁ := ((hq.inner _ zero_label).mono Ioc_subset_Icc_self).tendsto
  rw [show (endSlopes K Y).qo 0 = 1/2 from Slice.q_axis _ _] at h₀
  rw [show (endSlopes K Y).qi 0 = 1/2 from Slice.q_axis _ _] at h₁
  have hr := h.polar_power hx h₀ h₁ (by norm_num)
  norm_num [positiveLabels] at hr ⊢
  convert hr using 1 <;> ring_nf

end EM.Magnetosphere
end Kerr

