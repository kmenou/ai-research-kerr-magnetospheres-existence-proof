import KerrExtraction.Total
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence on the label interval

The dominating functions may vary. Convergence of their integrals and
pointwise convergence suffice. We prove the result by clipping at the
limiting density, so no common dominating function is required.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Kerr.total

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {f g : ℝ → ℝ} {F G : ι → ℝ → ℝ}

theorem dominated {b : ℝ → ℝ} (hF : ∀ i, ContinuousOn (F i) labels)
    (hb : IntervalIntegrable b volume 0 1)
    (hB : ∀ᶠ i in l, ∀ p ∈ positiveLabels, |F i p| ≤ b p)
    (ht : ∀ p ∈ positiveLabels, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => total (F i)) l (𝓝 (total f)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence b _ _ hb _
  · exact Eventually.of_forall fun i =>
      (intervalIntegrable_iff.mp (on_interval (hF i) zero_label wall_mem)).aestronglyMeasurable
  · filter_upwards [hB] with i hi
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun p hp => by rw [Real.norm_eq_abs]; exact hi p hp
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall ht

theorem clipped (hF : ∀ i, ContinuousOn (F i) labels) (hf : ContinuousOn f labels)
    (h₀ : ∀ i, ∀ p ∈ positiveLabels, 0 ≤ F i p) (h₁ : ∀ p ∈ positiveLabels, 0 ≤ f p)
    (ht : ∀ p ∈ positiveLabels, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => total (fun p => min (F i p) (f p))) l (𝓝 (total f)) := by
  refine dominated (fun i => (hF i).inf hf) (on_interval hf zero_label wall_mem)
    (Eventually.of_forall fun i p hp => ?_) ?_
  · rw [abs_of_nonneg (le_min (h₀ i p hp) (h₁ p hp))]
    exact min_le_right _ _
  intro p hp
  simpa only [min_self] using (ht p hp).min (tendsto_const_nhds (x := f p))

/-- A lower bound for every cluster value, expressed without extended reals. -/
theorem eventually_above (hF : ∀ i, ContinuousOn (F i) labels) (hf : ContinuousOn f labels)
    (h₀ : ∀ i, ∀ p ∈ positiveLabels, 0 ≤ F i p) (h₁ : ∀ p ∈ positiveLabels, 0 ≤ f p)
    (ht : ∀ p ∈ positiveLabels, Tendsto (fun i => F i p) l (𝓝 (f p)))
    {P : ℝ} (hp : P < total f) : ∀ᶠ i in l, P < total (F i) := by
  filter_upwards [(clipped hF hf h₀ h₁ ht).eventually_const_lt hp] with i hi
  exact hi.trans_le (mono ((hF i).inf hf) (hF i) (fun _ _ => min_le_left _ _))

theorem varying (hF : ∀ i, ContinuousOn (F i) labels) (hf : ContinuousOn f labels)
    (hG : ∀ i, ContinuousOn (G i) labels) (hg : ContinuousOn g labels)
    (h₀ : ∀ i, ∀ p ∈ positiveLabels, 0 ≤ F i p ∧ F i p ≤ G i p)
    (h₁ : ∀ p ∈ positiveLabels, 0 ≤ f p ∧ f p ≤ g p)
    (ht : ∀ p ∈ positiveLabels, Tendsto (fun i => F i p) l (𝓝 (f p)))
    (hu : ∀ p ∈ positiveLabels, Tendsto (fun i => G i p) l (𝓝 (g p)))
    (hm : Tendsto (fun i => total (G i)) l (𝓝 (total g))) :
    Tendsto (fun i => total (F i)) l (𝓝 (total f)) := by
  have hlow := clipped hF hf (fun i p hp => (h₀ i p hp).1) (fun p hp => (h₁ p hp).1) ht
  have hhigh := hm.sub (clipped (fun i => (hG i).sub (hF i)) (hg.sub hf)
    (fun i p hp => sub_nonneg.mpr (h₀ i p hp).2) (fun p hp => sub_nonneg.mpr (h₁ p hp).2)
    (fun p hp => (hu p hp).sub (ht p hp)))
  rw [sub hg hf, sub_sub_cancel] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun i => mono ((hF i).inf hf) (hF i) (fun _ _ => min_le_left _ _)) ?_
  intro i
  have hi := mono (((hG i).sub (hF i)).inf (hg.sub hf)) ((hG i).sub (hF i))
    (fun _ _ => min_le_left _ _)
  rw [sub (hG i) (hF i)] at hi
  exact le_sub_comm.mp hi

theorem absolute (hF : ∀ i, ContinuousOn (F i) labels) (hf : ContinuousOn f labels)
    (h₀ : ∀ i, ∀ p ∈ positiveLabels, 0 ≤ F i p) (h₁ : ∀ p ∈ positiveLabels, 0 ≤ f p)
    (ht : ∀ p ∈ positiveLabels, Tendsto (fun i => F i p) l (𝓝 (f p)))
    (hm : Tendsto (fun i => total (F i)) l (𝓝 (total f))) :
    Tendsto (fun i => total (fun p => |F i p - f p|)) l (𝓝 0) := by
  have hv := (hm.add_const (total f)).sub ((clipped hF hf h₀ h₁ ht).const_mul 2)
  rw [show total f + total f - 2 * total f = 0 by ring] at hv
  apply hv.congr
  intro i
  have hm' : ContinuousOn (fun p => (2:ℝ) * min (F i p) (f p)) labels :=
    continuousOn_const.mul ((hF i).inf hf)
  rw [← add (hF i) hf, ← scale, ← sub ((hF i).add hf) hm']
  apply congr
  intro p _
  dsimp only
  rcases le_total (F i p) (f p) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

omit [l.IsCountablyGenerated] in
theorem cap_error (hf : ContinuousOn f labels) (hg : ContinuousOn g labels)
    {p : ℝ} (hp : p ∈ labels) :
    |cumulative f p - cumulative g p| ≤ total (fun u => |f u - g u|) := by
  have ha := (hf.sub hg).abs
  have hh := band_nonneg ha (fun _ _ => abs_nonneg _) hp wall_mem hp.2
  rw [← cumulative_sub ha hp wall_mem] at hh
  rw [cumulative, cumulative, ← intervalIntegral.integral_sub
    (on_interval hf zero_label hp) (on_interval hg zero_label hp)]
  exact (intervalIntegral.abs_integral_le_integral_abs hp.1).trans (sub_nonneg.mp hh)

omit [l.IsCountablyGenerated] in
theorem caps_uniform (hF : ∀ i, ContinuousOn (F i) labels) (hf : ContinuousOn f labels)
    (ha : Tendsto (fun i => total (fun p => |F i p - f p|)) l (𝓝 0)) :
    TendstoUniformlyOn (fun i => cumulative (F i)) (cumulative f) l labels := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [ha.eventually_lt_const hε] with i hi
  intro p hp
  rw [dist_comm, Real.dist_eq]
  exact (cap_error (hF i) hf hp).trans_lt hi

end Kerr.total

