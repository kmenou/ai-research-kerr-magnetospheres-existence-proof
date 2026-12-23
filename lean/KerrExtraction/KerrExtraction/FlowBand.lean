import KerrExtraction.Deficit
import KerrExtraction.Potential

/-!
# A lower bound from two angular quantiles

The reciprocal of the normalized current is exactly the derivative of
the sum of the two angular potentials. Its integral on a band away from
the axis is determined by just two angles.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

def lengthD (K : Spin) (Y : ℝ → Slice) (δ : ℝ) := -endSum K Y δ

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {p δ : ℝ}

namespace EndFlow

variable (h : EndFlow K Y L)
include h

theorem sum_derivative (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (endSum K Y) ((flow K L p)⁻¹) labels p := by
  have hd := (DLine_angular K h.outer hp).add (DLine_angular K h.inner hp)
  have he : qLine K Y p 0 / p + qLine K Y p 1 / p = (flow K L p)⁻¹ := by
    have hb : (qLine K Y p 0 + qLine K Y p 1) * L.H p = -p * K.omegaH :=
      (h.signed.signed p hp).balance
    have hn := (h.signed.current_neg hp).ne
    have hpn := hp.1.ne'
    rw [← add_div, flow, inv_div]
    field_simp
    linarith
  rw [he] at hd
  exact hd

theorem band_inv (hd : δ ∈ positiveLabels) :
    IntervalIntegrable (fun p => (flow K L p)⁻¹) volume δ 1 ∧
    (∫ p in δ..1, (flow K L p)⁻¹) = lengthD K Y δ := by
  have hs : Icc δ 1 ⊆ positiveLabels := fun _ hp => ⟨hd.1.trans_le hp.1, hp.2⟩
  have hs' : Icc δ 1 ⊆ labels := hs.trans Ioc_subset_Icc_self
  have hc : ContinuousOn (fun p => (flow K L p)⁻¹) (Icc δ 1) :=
    (h.flow_continuous.mono hs').inv₀ (fun _ hp => (h.flow_pos (hs hp)).ne')
  have hint : IntervalIntegrable (fun p => (flow K L p)⁻¹) volume δ 1 :=
    hc.intervalIntegrable_of_Icc hd.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := endSum K Y) hd.2
    (fun _ hp => (h.sum_derivative (hs hp)).continuousWithinAt.mono hs')
    (fun _ hp => (h.sum_derivative (hs (Ioo_subset_Icc_self hp))).hasDerivAt
      (Icc_mem_nhds (hd.1.trans hp.1) hp.2)) hint
  have hz : endSum K Y 1 = 0 := by
    rw [endSum, DLine_wall K h.outer, DLine_wall K h.inner, add_zero]
  rw [hz, zero_sub] at he
  exact ⟨hint, he⟩

theorem length_pos (hd : δ ∈ interior) : 0 < lengthD K Y δ := by
  obtain ⟨hi, he⟩ := h.band_inv (Ioo_subset_Ioc_self hd)
  rw [← he]
  exact integral_strict_pos hi (fun _ hp => inv_pos.mpr (h.flow_pos
    (Ioo_subset_Ioc_self hp))) hd.1.le le_rfl hd.2

theorem flow_band (hd : δ ∈ positiveLabels) (c : ℝ) :
    2*c * (1-δ) ≤ Q K L + c^2 * lengthD K Y δ := by
  obtain ⟨hii, hi⟩ := h.band_inv hd
  have hd' := Ioc_subset_Icc_self hd
  have hb := on_interval h.flow_continuous hd' wall_mem
  have hc := hii.const_mul (c^2)
  have hlow : (∫ _p in δ..1, 2*c) ≤
      ∫ p in δ..1, flow K L p + c^2 * (flow K L p)⁻¹ := by
    apply intervalIntegral.integral_mono_on hd.2 (intervalIntegrable_const) (hb.add hc)
    intro p hp
    have hf := h.flow_pos (show p ∈ positiveLabels from ⟨hd.1.trans_le hp.1, hp.2⟩)
    apply le_of_mul_le_mul_right _ hf
    rw [add_mul, mul_assoc (c^2), inv_mul_cancel₀ hf.ne', mul_one]
    nlinarith [sq_nonneg (flow K L p - c)]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hb hc,
    intervalIntegral.integral_const_mul, hi] at hlow
  have hw := total.band_nonneg h.flow_continuous (fun _ hp => (h.flow_pos hp).le)
    zero_label hd' hd.1.le
  rw [← cumulative_sub h.flow_continuous hd' wall_mem] at hlow
  change 0 ≤ cumulative (flow K L) δ at hw
  change 2*c * (1-δ) ≤ cumulative (flow K L) 1 + _
  linarith

theorem flow_lower (hd : δ ∈ interior) :
    (1-δ)^2 / lengthD K Y δ ≤ Q K L := by
  have he := h.flow_band (Ioo_subset_Ioc_self hd) ((1-δ) / lengthD K Y δ)
  have hl := h.length_pos hd
  field_simp at he ⊢
  linarith

end EndFlow
end Kerr
