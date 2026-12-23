import KerrExtraction.EndLaws
import KerrExtraction.Current

/-!
# One power at both radial ends and in the exterior

The end integrals retain arbitrary finite functions for the two transverse
components. Equality holds on each flux cap, including the entire hemisphere.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

/-- An angular slice and two unspecified transverse coefficients of the field
in a regular chart. The energy and angular momentum fluxes do not use them. -/
structure TraceData where
  normal : ℝ → ℝ
  cross : ℝ → ℝ

def TraceData.field (d : TraceData) (A : Slice) (L : Loads) (t : ℝ) :=
  form (d.normal t) (A.pt t) (L.Ω (A.P t)) (d.cross t)

def horizonRing (K : Spin) (A : Slice) (L : Loads) (d : TraceData) (t : ℝ) :=
  ∫ _φ in (0:ℝ)..(2*Real.pi), energyCurrent (K.horizonMetric t) (d.field A L t) 1

def infinityRing (K : Spin) (A : Slice) (L : Loads) (d : TraceData) (t : ℝ) :=
  ∫ _φ in (0:ℝ)..(2*Real.pi), -energyCurrent (K.infinityMetric t) (d.field A L t) 1

def generatorRing (K : Spin) (A : Slice) (L : Loads) (d : TraceData) (t : ℝ) :=
  ∫ _φ in (0:ℝ)..(2*Real.pi), K.R K.rPlus *
    generatorPair (stressCov (K.horizonMetric t) (d.field A L t)) K.omegaH

def torqueRing (K : Spin) (A : Slice) (L : Loads) (d : TraceData) (t : ℝ) :=
  ∫ _φ in (0:ℝ)..(2*Real.pi), axialCurrent (K.horizonMetric t) (d.field A L t) 1

def traceCap (A : Slice) (f : ℝ → ℝ) (p : ℝ) := ∫ t in (0:ℝ)..(A.angle p), f t

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {t p x : ℝ}

theorem Slice.Regular.cap_substitution {A : Slice} (h : A.Regular)
    {g f : ℝ → ℝ} (hg : ContinuousOn g labels)
    (hf : ∀ t ∈ positiveLabels, f t = g (A.P t) * A.pt t) (hp : p ∈ labels) :
    IntervalIntegrable f volume 0 (A.angle p) ∧ traceCap A f p = cumulative g p := by
  have ht := h.angle_mem hp
  have hi := h.integrate hg hf zero_label ht ht.1
  rw [h.axis, h.label_angle hp] at hi
  exact hi

namespace SignedBoundary

variable (h : SignedBoundary K (endSlopes K Y) L)
include h

theorem horizon_ring (hi : (Y 1).Regular) (d : TraceData) (ht : t ∈ positiveLabels) :
    horizonRing K (Y 1) L d t = L.energy ((Y 1).P t) * (Y 1).pt t := by
  rw [horizonRing, intervalIntegral.integral_const, sub_zero, smul_eq_mul, TraceData.field,
    (h.horizon_currents hi ht _ _).1]
  unfold Loads.energy density
  ring

theorem infinity_ring (ho : (Y 0).Regular) (d : TraceData) (ht : t ∈ positiveLabels) :
    infinityRing K (Y 0) L d t = L.energy ((Y 0).P t) * (Y 0).pt t := by
  rw [infinityRing, intervalIntegral.integral_const, sub_zero, smul_eq_mul, TraceData.field,
    (h.outgoing_currents ho ht _ _).1]
  unfold Loads.energy density
  ring

theorem torque_ring (hi : (Y 1).Regular) (d : TraceData) (ht : t ∈ positiveLabels) :
    torqueRing K (Y 1) L d t = L.angular ((Y 1).P t) * (Y 1).pt t := by
  rw [torqueRing, intervalIntegral.integral_const, sub_zero, smul_eq_mul, TraceData.field,
    (h.horizon_currents hi ht _ _).2.1]
  unfold Loads.angular torque
  ring

theorem generator_ring (hi : (Y 1).Regular) (d : TraceData) (ht : t ∈ positiveLabels) :
    generatorRing K (Y 1) L d t = L.heat K ((Y 1).P t) * (Y 1).pt t := by
  rw [generatorRing, intervalIntegral.integral_const, sub_zero, smul_eq_mul, TraceData.field,
    (h.horizon_currents hi ht _ _).2.2, Loads.heat_eq]
  unfold Loads.angular torque
  ring

end SignedBoundary

namespace EM.Magnetosphere

variable {F : Tensor} (h : Magnetosphere K Y F)
include h

theorem angular_continuous : ContinuousOn (loads K Y F).angular labels :=
  continuousOn_const.mul h.loads_at_positive.2

theorem heat_continuous : ContinuousOn ((loads K Y F).heat K) labels :=
  (continuousOn_const.mul h.angular_continuous).sub h.continuous_energy

theorem conservation (hx : x ∈ interior) (hp : p ∈ labels) (di do' : TraceData) :
    let L := loads K Y F
    let fi := horizonRing K (Y 1) L di
    let fo := infinityRing K (Y 0) L do'
    IntervalIntegrable fi volume 0 ((Y 1).angle p) ∧
    IntervalIntegrable fo volume 0 ((Y 0).angle p) ∧
    traceCap (Y 1) fi p = capPower K Y F x p ∧
    capPower K Y F x p = traceCap (Y 0) fo p := by
  have hi := h.horizon.regular
  have ho := h.infinity.regular
  have he := hi.cap_substitution h.continuous_energy
    (fun _ ht => h.signed.horizon_ring hi di ht) hp
  have hf := ho.cap_substitution h.continuous_energy
    (fun _ ht => h.signed.infinity_ring ho do' ht) hp
  exact ⟨he.1, hf.1, he.2.trans (h.cap_eq hx hp).symm, (h.cap_eq hx hp).trans hf.2.symm⟩

theorem dissipation (hx : x ∈ interior) (hp : p ∈ positiveLabels) (d : TraceData) :
    let L := loads K Y F
    let A := Y 1
    let J := traceCap A (torqueRing K A L d) p
    let D := traceCap A (generatorRing K A L d) p
    let P := capPower K Y F x p
    0 < J ∧ 0 < D ∧ K.omegaH * J - P = D ∧ 0 < P ∧ P < K.omegaH * J := by
  have hm := Ioc_subset_Icc_self hp
  have hi := h.horizon.regular
  have ht := hi.cap_substitution h.angular_continuous
    (fun _ hu => h.signed.torque_ring hi d hu) hm
  have hd := hi.cap_substitution h.heat_continuous
    (fun _ hu => h.signed.generator_ring hi d hu) hm
  have ha := cumulative_strict_pos h.angular_continuous
    (fun _ hu => h.signed.angular_pos (Ioo_subset_Ioc_self hu)) hp
  have he := cumulative_strict_pos h.continuous_energy
    (fun _ hu => h.signed.energy_pos (Ioo_subset_Ioc_self hu)) hp
  have hh := cumulative_strict_pos h.heat_continuous
    (fun _ hu => h.signed.heat_pos (Ioo_subset_Ioc_self hu)) hp
  have eq : K.omegaH * cumulative (loads K Y F).angular p - (loads K Y F).power p =
      cumulative ((loads K Y F).heat K) p := by
    unfold Loads.power cumulative Loads.heat
    rw [intervalIntegral.integral_sub
      ((on_interval h.angular_continuous zero_label hm).const_mul _)
      (on_interval h.continuous_energy zero_label hm), intervalIntegral.integral_const_mul]
  dsimp only
  rw [ht.2, hd.2, h.cap_eq hx hm]
  exact ⟨ha, hh, eq, he, sub_pos.mp (eq.symm ▸ hh)⟩

end EM.Magnetosphere
end Kerr

