import KerrExtraction.Weight
import KerrExtraction.MaxwellPower

/-!
# Spin-normalized energy and angular momentum

The results use only the two signed ends, C¹ angular data and continuity
of the current and energy. This allows a missing limit for Ω at the pole.
-/

noncomputable section

open Set

namespace Kerr

def speed (K : Spin) (L : Loads) (p : ℝ) := L.Ω p / K.omegaH
def flow (K : Spin) (L : Loads) (p : ℝ) := -L.H p / K.omegaH
def work (K : Spin) (L : Loads) (p : ℝ) := speed K L p * flow K L p
def Q (K : Spin) (L : Loads) := total (flow K L)
def E (K : Spin) (L : Loads) := total (work K L)

theorem energy_work (K : Spin) (L : Loads) (p : ℝ) :
    L.energy p = (2 * Real.pi * K.omegaH ^ 2) * work K L p := by
  have hn := K.omegaH_pos.ne'
  unfold Loads.energy density work speed flow
  field_simp

theorem power_E (K : Spin) (L : Loads) :
    L.powerN = (2 * Real.pi * K.omegaH ^ 2) * E K L := by
  unfold E
  rw [← total.scale]
  exact total.congr (fun p _ => energy_work K L p)

theorem angular_Q (K : Spin) (L : Loads) :
    total L.angular = (2 * Real.pi * K.omegaH) * Q K L := by
  unfold Q
  rw [← total.scale]
  apply total.congr
  intro p _
  have hn := K.omegaH_pos.ne'
  unfold Loads.angular torque flow
  field_simp

structure EndFlow (K : Spin) (Y : ℝ → Slice) (L : Loads) : Prop where
  outer : (Y 0).Regular
  inner : (Y 1).Regular
  signed : SignedBoundary K (endSlopes K Y) L
  current : ContinuousOn L.H labels
  energy : ContinuousOn L.energy labels

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {p : ℝ}

theorem RegularEnds.endFlow (h : RegularEnds K Y L) : EndFlow K Y L :=
  ⟨h.slices 0 zero_label, h.slices 1 wall_mem, h.signed, h.loads.2, L.energy_continuous h.loads⟩

theorem EM.Magnetosphere.endFlow {F : Tensor} (h : EM.Magnetosphere K Y F) :
    EndFlow K Y (EM.loads K Y F) :=
  ⟨h.infinity.regular, h.horizon.regular, h.signed, h.loads_at_positive.2, h.continuous_energy⟩

namespace EndFlow

variable (h : EndFlow K Y L)
include h

theorem flow_continuous : ContinuousOn (flow K L) labels :=
  h.current.neg.div_const _

theorem work_continuous : ContinuousOn (work K L) labels := by
  have he := h.energy.div_const (2 * Real.pi * K.omegaH ^ 2)
  refine he.congr fun p _ => ?_
  dsimp only
  rw [energy_work K L, mul_div_cancel_left₀ _ (by
    have hπ := Real.pi_pos
    have hΩ := K.omegaH_pos
    positivity)]

theorem speed_bounds (hp : p ∈ positiveLabels) : 0 < speed K L p ∧ speed K L p < 1 :=
  ⟨div_pos (h.signed.rotation hp).1 K.omegaH_pos,
    (div_lt_one K.omegaH_pos).mpr (h.signed.rotation hp).2⟩

theorem flow_pos (hp : p ∈ positiveLabels) : 0 < flow K L p :=
  div_pos (neg_pos.mpr (h.signed.current_neg hp)) K.omegaH_pos

theorem Q_pos : 0 < Q K L :=
  total.pos h.flow_continuous (fun _ hp => h.flow_pos hp)

theorem E_pos : 0 < E K L :=
  total.pos h.work_continuous (fun _ hp => mul_pos (h.speed_bounds hp).1 (h.flow_pos hp))

theorem outer_flow (hp : p ∈ positiveLabels) :
    flow K L p = weight K Y 0 p * speed K L p := by
  have hq : weight K Y 0 p * (endSlopes K Y).qo p = p := weight_q K h.outer hp
  have ho := (h.signed.signed p hp).outgoing
  unfold flow speed
  rw [← mul_div_assoc]
  apply congrArg (· / K.omegaH)
  apply mul_left_cancel₀ (h.signed.outer_pos p hp).ne'
  linear_combination -ho - L.Ω p * hq

theorem inner_flow (hp : p ∈ positiveLabels) :
    flow K L p = weight K Y 1 p * (1 - speed K L p) := by
  have hq : weight K Y 1 p * (endSlopes K Y).qi p = p := weight_q K h.inner hp
  have hi := (h.signed.signed p hp).future
  unfold flow speed
  rw [one_sub_div K.omegaH_pos.ne', ← mul_div_assoc]
  apply congrArg (· / K.omegaH)
  apply mul_left_cancel₀ (h.signed.inner_pos p hp).ne'
  linear_combination -hi - (K.omegaH - L.Ω p) * hq

theorem speed_half (hp : p ∈ positiveLabels) :
    speed K L p = 1 / 2 ↔ (endSlopes K Y).qo p = (endSlopes K Y).qi p := by
  rw [speed, h.signed.rotation_ratio hp,
    div_eq_div_iff (add_pos (h.signed.outer_pos p hp) (h.signed.inner_pos p hp)).ne'
      (by norm_num : (2:ℝ) ≠ 0)]
  constructor <;> intro he <;> linarith

end EndFlow
end Kerr
