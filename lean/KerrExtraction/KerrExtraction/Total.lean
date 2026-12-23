import KerrExtraction.Intervals

/-!
# Continuous integrands on the flux interval

Strictness in the integrated power inequalities will follow from differentiating
a nondecreasing cumulative integral with equal endpoint values.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

def total (f : ℝ → ℝ) : ℝ := ∫ p in (0:ℝ)..1, f p

namespace total

variable {f g : ℝ → ℝ}

theorem congr (h : EqOn f g positiveLabels) : total f = total g :=
  integral_congr_Ioc zero_le_one (fun _ hp => h hp)

theorem sub (hf : ContinuousOn f labels) (hg : ContinuousOn g labels) :
    total (fun p => f p - g p) = total f - total g :=
  intervalIntegral.integral_sub (on_interval hf zero_label wall_mem)
    (on_interval hg zero_label wall_mem)

theorem add (hf : ContinuousOn f labels) (hg : ContinuousOn g labels) :
    total (fun p => f p + g p) = total f + total g :=
  intervalIntegral.integral_add (on_interval hf zero_label wall_mem)
    (on_interval hg zero_label wall_mem)

theorem scale (c : ℝ) (f : ℝ → ℝ) : total (fun p => c * f p) = c * total f :=
  intervalIntegral.integral_const_mul c f

theorem div (f : ℝ → ℝ) (c : ℝ) : total (fun p => f p / c) = total f / c :=
  intervalIntegral.integral_div c f

theorem zero : total (fun _ => 0) = 0 := by simp [total]

theorem pos (hc : ContinuousOn f labels) (hp : ∀ p ∈ positiveLabels, 0 < f p) :
    0 < total f :=
  cumulative_strict_pos hc (fun _ h => hp _ (Ioo_subset_Ioc_self h)) wall_label

theorem mono (hf : ContinuousOn f labels) (hg : ContinuousOn g labels)
    (h : ∀ p ∈ positiveLabels, f p ≤ g p) : total f ≤ total g :=
  intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (on_interval hf zero_label wall_mem) (on_interval hg zero_label wall_mem)
    (fun p hp => h p (Ioo_subset_Ioc_self hp))

theorem nonneg (hf : ContinuousOn f labels) (hn : ∀ p ∈ positiveLabels, 0 ≤ f p) :
    0 ≤ total f := by
  rw [← zero]
  exact mono continuousOn_const hf hn

theorem band_nonneg (hf : ContinuousOn f labels) (hn : ∀ p ∈ positiveLabels, 0 ≤ f p)
    {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b) :
    0 ≤ ∫ p in a..b, f p := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (on_interval (continuousOn_const (c := (0:ℝ))) ha hb) (on_interval hf ha hb)
    (fun p hp => hn p ⟨ha.1.trans_lt hp.1, hp.2.le.trans hb.2⟩)
  simpa using h

theorem eq_zero_iff (hf : ContinuousOn f labels) (hn : ∀ p ∈ positiveLabels, 0 ≤ f p) :
    total f = 0 ↔ ∀ p ∈ positiveLabels, f p = 0 := by
  refine ⟨fun he p hp => ?_, fun h => (congr (g := fun _ => 0)
    (fun p hp => h p hp)).trans zero⟩
  have hc : EqOn (cumulative f) (fun _ => 0) labels := by
    intro t ht
    have hu := band_nonneg hf hn ht wall_mem ht.2
    rw [← cumulative_sub hf ht wall_mem, show cumulative f 1 = 0 from he] at hu
    exact le_antisymm (sub_nonneg.mp hu) (band_nonneg hf hn zero_label ht ht.1)
  have hm := Ioc_subset_Icc_self hp
  have hd := (hasDerivWithinAt_const p labels (0:ℝ)).congr_of_mem hc hm
  exact (cumulative_derivWithin hf hm).symm.trans
    (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hm))

end total

end Kerr
