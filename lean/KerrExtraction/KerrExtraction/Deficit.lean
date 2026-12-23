import KerrExtraction.Normalized

/-!
# Exact power deficits at either end

Completing two squares gives bounds at prescribed angular momentum and
the sharp half-speed ceiling for fixed horizon data. All equalities hold
on the entire interval of positive labels including the equatorial wall.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

def discrepancy (K : Spin) (Y : ℝ → Slice) (L : Loads) (x c p : ℝ) :=
  weight K Y x p * (speed K L p - c)^2

def gap (K : Spin) (Y : ℝ → Slice) (L : Loads) (x c : ℝ) :=
  total (discrepancy K Y L x c)

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p : ℝ}

theorem certify_gap {f : ℝ → ℝ} (hy : (Y x).Regular) (c : ℝ)
    (hc : ContinuousOn f labels) (he : EqOn (discrepancy K Y L x c) f positiveLabels) :
    IntervalIntegrable (discrepancy K Y L x c) volume 0 1 ∧
    gap K Y L x c = total f ∧
    0 ≤ gap K Y L x c ∧
    (gap K Y L x c = 0 ↔ ∀ p ∈ positiveLabels, speed K L p = c) := by
  have hn : ∀ p ∈ positiveLabels, 0 ≤ f p := by
    intro p hp
    rw [← he hp]
    exact mul_nonneg (weight_pos K hy hp).le (sq_nonneg _)
  have hgap : gap K Y L x c = total f := total.congr he
  have hcongr : EqOn (discrepancy K Y L x c) f (uIoc 0 1) := by
    rwa [uIoc_of_le zero_le_one]
  refine ⟨(intervalIntegrable_congr hcongr).mpr (on_interval hc zero_label wall_mem),
    hgap, hgap.symm ▸ total.nonneg hc hn, ?_⟩
  rw [hgap, total.eq_zero_iff hc hn]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [← he hp, discrepancy, mul_eq_zero, or_iff_right (weight_pos K hy hp).ne',
    sq_eq_zero_iff, sub_eq_zero]

namespace EndFlow

variable (h : EndFlow K Y L)
include h

theorem outer_square (hp : p ∈ positiveLabels) (c : ℝ) :
    discrepancy K Y L 0 c p =
    work K L p - 2*c * flow K L p + c^2 * weight K Y 0 p := by
  rw [discrepancy, work, h.outer_flow hp]
  ring

theorem inner_square (hp : p ∈ positiveLabels) (c : ℝ) :
    discrepancy K Y L 1 c p =
    (1-c)^2 * weight K Y 1 p + (2*c-1) * flow K L p - work K L p := by
  rw [discrepancy, work, h.inner_flow hp]
  ring

theorem outer_gap (c : ℝ) :
    IntervalIntegrable (discrepancy K Y L 0 c) volume 0 1 ∧
    gap K Y L 0 c = E K L - 2*c * Q K L + c^2 * moment K Y 0 ∧
    0 ≤ gap K Y L 0 c ∧
    (gap K Y L 0 c = 0 ↔ ∀ p ∈ positiveLabels, speed K L p = c) := by
  have hj := continuousOn_const (c := 2*c) |>.mul h.flow_continuous
  have ha := continuousOn_const (c := c^2) |>.mul (weight_continuous K h.outer)
  have hw := h.work_continuous
  have g := certify_gap (K := K) (L := L) h.outer c ((hw.sub hj).add ha)
    (fun _ hp => h.outer_square hp c)
  rw [total.add (hw.sub hj) ha, total.sub hw hj, total.scale, total.scale] at g
  exact g

theorem inner_gap (c : ℝ) :
    IntervalIntegrable (discrepancy K Y L 1 c) volume 0 1 ∧
    gap K Y L 1 c = (1-c)^2 * moment K Y 1 + (2*c-1) * Q K L - E K L ∧
    0 ≤ gap K Y L 1 c ∧
    (gap K Y L 1 c = 0 ↔ ∀ p ∈ positiveLabels, speed K L p = c) := by
  have hj := continuousOn_const (c := 2*c-1) |>.mul h.flow_continuous
  have ha := continuousOn_const (c := (1-c)^2) |>.mul (weight_continuous K h.inner)
  have hw := h.work_continuous
  have g := certify_gap (K := K) (L := L) h.inner c ((ha.add hj).sub hw)
    (fun _ hp => h.inner_square hp c)
  rw [total.sub (ha.add hj) hw, total.add ha hj, total.scale, total.scale] at g
  exact g

theorem at_half_speed :
    E K L + gap K Y L 1 (1/2) = moment K Y 1 / 4 ∧
    E K L ≤ moment K Y 1 / 4 ∧
    (E K L = moment K Y 1 / 4 ↔
      ∀ p ∈ positiveLabels, (endSlopes K Y).qo p = (endSlopes K Y).qi p) := by
  obtain ⟨_, he, hn, hz⟩ := h.inner_gap (1/2)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show E K L = moment K Y 1 / 4 ↔ gap K Y L 1 (1/2) = 0 from
    ⟨fun _ => by linarith, fun _ => by linarith⟩, hz]
  exact forall_congr' fun _ => forall_congr' fun hp => h.speed_half hp

theorem fixed_torque :
    E K L - Q K L ^ 2 / moment K Y 0 = gap K Y L 0 (Q K L / moment K Y 0) ∧
    Q K L - Q K L ^ 2 / moment K Y 1 - E K L =
      gap K Y L 1 (1 - Q K L / moment K Y 1) ∧
    Q K L ^ 2 / moment K Y 0 ≤ E K L ∧
    E K L ≤ Q K L - Q K L ^ 2 / moment K Y 1 := by
  obtain ⟨_, ho, hon, _⟩ := h.outer_gap (Q K L / moment K Y 0)
  obtain ⟨_, hi, hin, _⟩ := h.inner_gap (1 - Q K L / moment K Y 1)
  have heo : E K L - Q K L ^ 2 / moment K Y 0 =
      gap K Y L 0 (Q K L / moment K Y 0) := by
    rw [ho]
    have hn := (moment_pos K h.outer).ne'
    field_simp
    ring
  have hei : Q K L - Q K L ^ 2 / moment K Y 1 - E K L =
      gap K Y L 1 (1 - Q K L / moment K Y 1) := by
    rw [hi]
    have hn := (moment_pos K h.inner).ne'
    field_simp
    ring
  exact ⟨heo, hei, sub_nonneg.mp (heo.symm ▸ hon), sub_nonneg.mp (hei.symm ▸ hin)⟩

end EndFlow
end Kerr
