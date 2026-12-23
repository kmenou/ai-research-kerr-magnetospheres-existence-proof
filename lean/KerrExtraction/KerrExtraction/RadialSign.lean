import KerrExtraction.RadialNull

/-!
# Sign rigidity of the radial family

The square identity gives a constant sign. It cannot change on positive
flux labels because the angular derivative has no zeros off the axis.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.EM.Solution

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x t p : ℝ}
  (h : Solution K Y F) (hr : Radial Y)
include h hr

theorem radial_current_sq (hx : x ∈ interior) (ht : t ∈ labels) :
    (loads K Y F).H ((Y x).P t) ^ 2 = ((Y x).pt t / K.a) ^ 2 := by
  rw [div_pow]
  exact sub_eq_zero.mp (h.radial_balance_zero hr hx ht)

theorem radial_current_ne (hp : p ∈ positiveLabels) : (loads K Y F).H p ≠ 0 := by
  have hy := h.slices _ reference_mem
  have ht := hy.angle_positive hp
  have he := h.radial_current_sq hr reference_mem (Ioc_subset_Icc_self ht)
  rw [hy.label_angle (Ioc_subset_Icc_self hp)] at he
  intro h₀
  have hv := sq_pos_of_pos (div_pos (hy.pt_pos _ ht) K.pos)
  rw [← he, h₀] at hv
  norm_num at hv

theorem radial_current_sign :
    (∀ p ∈ positiveLabels, 0 < (loads K Y F).H p) ∨
    (∀ p ∈ positiveLabels, (loads K Y F).H p < 0) := by
  let H := (loads K Y F).H
  have hc (p : ℝ) (hp : p ∈ positiveLabels) : ContinuousOn H (Icc p 1) :=
    h.loads_at_positive.2.mono (Icc_subset_Icc_left hp.1.le)
  rcases (h.radial_current_ne hr wall_label).lt_or_gt with hw|hw
  · right
    intro p hp
    by_contra! hf
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hp.2 (hc p hp)
      (show (0:ℝ) ∈ Icc _ _ from ⟨hw.le,hf⟩)
    exact h.radial_current_ne hr (show q ∈ positiveLabels from ⟨hp.1.trans_le hq.1,hq.2⟩) he
  left
  intro p hp
  by_contra! hf
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hp.2 (hc p hp)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hf,hw.le⟩)
  exact h.radial_current_ne hr (show q ∈ positiveLabels from ⟨hp.1.trans_le hq.1,hq.2⟩) he

theorem radial_current :
    ∃ ε : ℝ, ε^2 = 1 ∧ ∀ x ∈ interior, ∀ t ∈ positiveLabels,
      (loads K Y F).H ((Y x).P t) = ε * (Y x).pt t / K.a := by
  rcases h.radial_current_sign hr with hp|hn
  · refine ⟨1,by norm_num,?_⟩
    intro x hx t ht
    have hv := div_pos ((h.slices _ hx).pt_pos _ ht) K.pos
    have he := h.radial_current_sq hr hx (Ioc_subset_Icc_self ht)
    rw [one_mul]
    exact (sq_eq_sq₀ (hp _ ((h.slices _ hx).positive ht)).le hv.le).mp he
  refine ⟨-1,by norm_num,?_⟩
  intro x hx t ht
  have hv := div_pos ((h.slices _ hx).pt_pos _ ht) K.pos
  have he := h.radial_current_sq hr hx (Ioc_subset_Icc_self ht)
  have hw := neg_pos.mpr (hn _ ((h.slices _ hx).positive ht))
  rw [neg_one_mul, neg_div, ← neg_eq_iff_eq_neg]
  exact (sq_eq_sq₀ hw.le hv.le).mp (by rw [neg_sq, he])

theorem radial_classification :
    ∃ ε : ℝ, ε^2 = 1 ∧ ∀ z ∈ openBox,
      let L := loads K Y F
      let p := psi Y z
      L.Ω p = 1 / (K.a * s z.2) ∧
      L.H p = ε * psiT Y z / K.a ∧
      fieldSquare (blMetric K z) (F z) = 0 := by
  obtain ⟨ε,he,hH⟩ := h.radial_current hr
  exact ⟨ε,he,fun _ hz => ⟨h.radial_speed hr hz, hH _ hz.1 _ (Ioo_subset_Ioc_self hz.2),
    h.radial_null hr hz⟩⟩

end Kerr.EM.Solution
