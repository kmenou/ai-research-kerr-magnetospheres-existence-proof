import KerrExtraction.Boundary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cumulative flux on the physical interval

The totalized integral used by Lean returns zero on some nonintegrable functions.
The positivity lemmas always check integrability. Endpoint derivatives are
relative to the interval. The values chosen outside the interval play no role.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace Kerr

abbrev labels := Icc (0 : ℝ) 1
abbrev positiveLabels := Ioc (0 : ℝ) 1
abbrev interior := Ioo (0 : ℝ) 1

theorem zero_label : (0 : ℝ) ∈ labels := ⟨le_rfl, zero_le_one⟩
theorem wall_label : (1 : ℝ) ∈ positiveLabels := ⟨zero_lt_one, le_rfl⟩
theorem wall_mem : (1 : ℝ) ∈ labels := ⟨zero_le_one, le_rfl⟩

theorem sublabels {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) : uIcc a b ⊆ labels :=
  uIcc_subset_Icc ha hb

theorem on_interval {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) :
    IntervalIntegrable f volume a b :=
  (hf.mono (sublabels ha hb)).intervalIntegrable

/-- Congruence with the lower endpoint omitted. This avoids the polar coordinate
singularity without relying on a value of the inverse metric at the pole. -/
theorem integral_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  exact Eventually.of_forall h

/-- An integral over labels from the pole to the specified cap. -/
def cumulative (f : ℝ → ℝ) (p : ℝ) : ℝ := ∫ x in (0 : ℝ)..p, f x

@[simp] theorem cumulative_zero (f : ℝ → ℝ) : cumulative f 0 = 0 :=
  intervalIntegral.integral_same

theorem cumulative_sub {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    {a b : ℝ} (ha : a ∈ labels) (hb : b ∈ labels) :
    cumulative f b - cumulative f a = ∫ x in a..b, f x :=
  intervalIntegral.integral_interval_sub_left
    (on_interval hf zero_label hb) (on_interval hf zero_label ha)

/-- One-sided versions at 0 and 1 follow by extending a continuous integrand
constantly outside the physical interval and restricting the resulting integral. -/
theorem cumulative_hasDerivWithinAt {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    {p : ℝ} (hp : p ∈ labels) :
    HasDerivWithinAt (cumulative f) (f p) labels p := by
  let g := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (labels.restrict f)
  have hg : Continuous g :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hf)
  have geq : ∀ x ∈ labels, f x = g x := by
    intro x hx
    exact (IccExtend_of_mem zero_le_one (labels.restrict f) hx).symm
  have ceq : ∀ x ∈ labels, cumulative f x = cumulative g x := by
    intro x hx
    exact intervalIntegral.integral_congr
      (fun z hz => geq z (sublabels zero_label hx hz))
  have hD : HasDerivAt (cumulative g) (g p) p :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurable.stronglyMeasurableAtFilter) hg.continuousAt
  rw [geq p hp]
  exact hD.hasDerivWithinAt.congr ceq (ceq p hp)

theorem cumulative_derivWithin {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    {p : ℝ} (hp : p ∈ labels) :
    derivWithin (cumulative f) labels p = f p :=
  (cumulative_hasDerivWithinAt hf hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

theorem cumulative_hasDerivAt {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    {p : ℝ} (hp : p ∈ interior) :
    HasDerivAt (cumulative f) (f p) p :=
  (cumulative_hasDerivWithinAt hf (Ioo_subset_Icc_self hp)).hasDerivAt
    (Icc_mem_nhds hp.1 hp.2)

theorem integral_strict_pos {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ p ∈ interior, 0 < f p)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) : 0 < ∫ p in a..b, f p :=
  intervalIntegral.intervalIntegral_pos_of_pos_on hf
    (fun p hp => h p ⟨ha.trans_lt hp.1, hp.2.trans_le hb⟩) hab

theorem cumulative_strictMonoOn {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    (h : ∀ p ∈ interior, 0 < f p) : StrictMonoOn (cumulative f) labels := by
  intro a ha b hb hab
  rw [← sub_pos, cumulative_sub hf ha hb]
  exact integral_strict_pos (on_interval hf ha hb) h ha.1 hb.2 hab

theorem cumulative_strict_pos {f : ℝ → ℝ} (hf : ContinuousOn f labels)
    (h : ∀ p ∈ interior, 0 < f p) {p : ℝ} (hp : p ∈ positiveLabels) :
    0 < cumulative f p :=
  integral_strict_pos (on_interval hf zero_label (Ioc_subset_Icc_self hp)) h
    le_rfl hp.2 hp.1

end Kerr
