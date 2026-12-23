import KerrExtraction.Profiles
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Angular flux coordinates on a sphere

Only the angular derivative matters to the radial flux. The radial derivative
is kept arbitrary here, so these lemmas apply to every compatible radial jet.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

structure Slice where
  P : ℝ → ℝ
  pr : ℝ → ℝ
  pt : ℝ → ℝ

namespace Slice

/-- Monotone C¹ angular data on a northern hemisphere. -/
structure Regular (Y : Slice) : Prop where
  axis : Y.P 0 = 0
  wall : Y.P 1 = 1
  angular : ∀ t ∈ labels, HasDerivWithinAt Y.P (Y.pt t) labels t
  continuous_pt : ContinuousOn Y.pt labels
  pt_pos : ∀ t ∈ positiveLabels, 0 < Y.pt t

namespace Regular

variable {Y : Slice} (h : Y.Regular)
include h

theorem continuous : ContinuousOn Y.P labels :=
  fun t ht => (h.angular t ht).continuousWithinAt

theorem derivative {t : ℝ} (ht : t ∈ interior) : HasDerivAt Y.P (Y.pt t) t :=
  (h.angular t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem strictMono : StrictMonoOn Y.P labels := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuous
  intro t ht
  change t ∈ _root_.interior (Icc (0 : ℝ) 1) at ht
  rw [interior_Icc] at ht
  rw [(h.derivative ht).deriv]
  exact h.pt_pos t (Ioo_subset_Ioc_self ht)

theorem maps : MapsTo Y.P labels labels := by
  intro t ht
  exact ⟨h.axis ▸ h.strictMono.monotoneOn zero_label ht ht.1,
    h.wall ▸ h.strictMono.monotoneOn ht wall_mem ht.2⟩

theorem positive {t : ℝ} (ht : t ∈ positiveLabels) : Y.P t ∈ positiveLabels := by
  have ht' := Ioc_subset_Icc_self ht
  have h₀ := h.strictMono zero_label ht' ht.1
  rw [h.axis] at h₀
  exact ⟨h₀, (h.maps ht').2⟩

theorem open_image {t : ℝ} (ht : t ∈ interior) : Y.P t ∈ interior := by
  have h₁ := h.strictMono (Ioo_subset_Icc_self ht) wall_mem ht.2
  rw [h.wall] at h₁
  exact ⟨(h.positive (Ioo_subset_Ioc_self ht)).1, h₁⟩

theorem onto (p : ℝ) (hp : p ∈ labels) : ∃ t ∈ labels, Y.P t = p := by
  have hu := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) h.continuous
  rw [h.axis, h.wall] at hu
  exact hu hp

theorem pullback {g : ℝ → ℝ} (hg : ContinuousOn g labels) :
    ContinuousOn (fun t => g (Y.P t) * Y.pt t) labels :=
  (hg.comp h.continuous h.maps).mul h.continuous_pt

/-- Substitution from polar coordinate to flux label on any subinterval.
Continuity and derivatives are needed only on the physical interval. -/
theorem substitute {g : ℝ → ℝ} (hg : ContinuousOn g labels)
    {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) :
    (∫ t in a..b, g (Y.P t) * Y.pt t) = ∫ p in Y.P a..Y.P b, g p := by
  have hsub := sublabels ha hb
  refine intervalIntegral.integral_comp_mul_deriv'' (h.continuous.mono hsub) ?_
    (h.continuous_pt.mono hsub) (hg.mono ?_)
  · intro t ht
    have hl : 0 ≤ min a b := le_min ha.1 hb.1
    have hr : max a b ≤ 1 := max_le ha.2 hb.2
    exact (h.derivative ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩).hasDerivWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact h.maps (hsub hx)

theorem integrate {g F : ℝ → ℝ} (hg : ContinuousOn g labels)
    (hF : ∀ t ∈ positiveLabels, F t = g (Y.P t) * Y.pt t)
    {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b) :
    IntervalIntegrable F volume a b ∧
      (∫ t in a..b, F t) = ∫ p in Y.P a..Y.P b, g p := by
  have he : EqOn F (fun t => g (Y.P t) * Y.pt t) (uIoc a b) := by
    rw [uIoc_of_le hab]
    exact fun t ht => hF t ⟨ha.1.trans_lt ht.1, ht.2.trans hb.2⟩
  refine ⟨(intervalIntegrable_congr he).mpr (on_interval (h.pullback hg) ha hb), ?_⟩
  rw [← h.substitute hg ha hb]
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ hx => he hx)

end Regular

end Slice

end Kerr
