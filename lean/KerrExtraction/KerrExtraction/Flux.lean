import KerrExtraction.Slice
import KerrExtraction.Stress

/-!
# Physical surface integrals

The outward energy and angular momentum refer to unit Boyer–Lindquist
Killing time on a cylinder of fixed exterior radius. Integrating the two-form
itself over a cap gives magnetic flux 2π p. Neither a presumed power functional
nor the value of a component of the stress tensor is an input to the definitions.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

/-- Physical magnetic flux in the cap with label p, in the prescribed normalization. -/
def magneticFlux (p : ℝ) : ℝ := 2 * Real.pi * p

namespace Slice

variable (Y : Slice) (K : Spin) (L : Loads) (r t : ℝ)

def F : Mat := K.field r t (Y.pr t) (Y.pt t) (L.Ω (Y.P t)) (L.H (Y.P t))

/-- The ring integrals are in the azimuth φ. The integrands are axisymmetric. -/
def energyRing : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), energyCurrent (K.metric r t) (Y.F K L r t) 1

def angularRing : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), axialCurrent (K.metric r t) (Y.F K L r t) 1

def magneticRing : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), Y.F K L r t 2 3

def surfacePower (a b : ℝ) : ℝ := ∫ x in a..b, Y.energyRing K L r x
def surfaceTorque (a b : ℝ) : ℝ := ∫ x in a..b, Y.angularRing K L r x
def surfaceFlux (a b : ℝ) : ℝ := ∫ x in a..b, Y.magneticRing K L r x

variable {K r t}

theorem energyRing_eq (hr : K.rPlus < r) (ht : t ∈ positiveLabels) :
    Y.energyRing K L r t = L.energy (Y.P t) * Y.pt t := by
  have h := (K.currents hr ht (Y.pr t) (Y.pt t) (L.Ω (Y.P t)) (L.H (Y.P t))).1
  rw [energyRing, intervalIntegral.integral_const, smul_eq_mul, sub_zero, F, h]
  unfold Loads.energy density
  ring

theorem angularRing_eq (hr : K.rPlus < r) (ht : t ∈ positiveLabels) :
    Y.angularRing K L r t = L.angular (Y.P t) * Y.pt t := by
  have h := (K.currents hr ht (Y.pr t) (Y.pt t) (L.Ω (Y.P t)) (L.H (Y.P t))).2.2.1
  rw [angularRing, intervalIntegral.integral_const, smul_eq_mul, sub_zero, F, h]
  unfold Loads.angular torque
  ring

theorem magneticRing_eq (K : Spin) (r t : ℝ) :
    Y.magneticRing K L r t = 2 * Real.pi * Y.pt t := by
  rw [magneticRing, intervalIntegral.integral_const, smul_eq_mul, sub_zero, F, Spin.field,
    form_entries]
  rfl

/-- The local energy and angular momentum currents have no component across
the magnetic surface, even before imposing either end sign. -/
theorem tangent (hr : K.rPlus < r) (ht : t ∈ positiveLabels) :
    let g := K.metric r t
    let f := Y.F K L r t
    Y.pr t * energyCurrent g f 1 + Y.pt t * energyCurrent g f 2 = 0 ∧
    Y.pr t * axialCurrent g f 1 + Y.pt t * axialCurrent g f 2 = 0 := by
  obtain ⟨a, b, c, d⟩ :=
    K.currents hr ht (Y.pr t) (Y.pt t) (L.Ω (Y.P t)) (L.H (Y.P t))
  simp only [F, a, b, c, d]
  constructor <;> ring

namespace Regular

variable {Y L} {a b : ℝ} {q : Slopes} (h : Y.Regular)
include h

theorem stress_integral (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b) :
    IntervalIntegrable (Y.energyRing K L r) volume a b ∧
    Y.surfacePower K L r a b = ∫ p in Y.P a..Y.P b, L.energy p :=
  h.integrate (L.energy_continuous hc) (fun _ ht => Y.energyRing_eq L hr ht) ha hb hab

theorem angular_integral (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b) :
    IntervalIntegrable (Y.angularRing K L r) volume a b ∧
    Y.surfaceTorque K L r a b = ∫ p in Y.P a..Y.P b, L.angular p :=
  h.integrate (L.angular_continuous hc) (fun _ ht => Y.angularRing_eq L hr ht) ha hb hab

theorem flux_integral (K : Spin) (L : Loads) (r : ℝ)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b) :
    IntervalIntegrable (Y.magneticRing K L r) volume a b ∧
      Y.surfaceFlux K L r a b = magneticFlux (Y.P b) - magneticFlux (Y.P a) := by
  have E := h.integrate (g := fun _ => 2 * Real.pi) (F := Y.magneticRing K L r)
    continuousOn_const (fun t _ => Y.magneticRing_eq L K r t) ha hb hab
  refine ⟨E.1, E.2.trans ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  unfold magneticFlux
  ring

theorem flux_cap (K : Spin) (L : Loads) (r : ℝ) (ht : t ∈ labels) :
    Y.surfaceFlux K L r 0 t = magneticFlux (Y.P t) := by
  rw [(h.flux_integral K L r zero_label ht ht.1).2, h.axis]
  simp [magneticFlux]

theorem power_cap (hr : K.rPlus < r) (hc : L.ContinuousLoads) (ht : t ∈ labels) :
    Y.surfacePower K L r 0 t = L.power (Y.P t) := by
  rw [(h.stress_integral hr hc zero_label ht ht.1).2, h.axis]
  rfl

theorem power_hemisphere (hr : K.rPlus < r) (hc : L.ContinuousLoads) :
    Y.surfacePower K L r 0 1 = L.powerN := by
  rw [h.power_cap hr hc wall_mem, h.wall]
  rfl

theorem outward (hr : K.rPlus < r) (hB : SignedBoundary K q L)
    (ht : t ∈ positiveLabels) :
    energyCurrent (K.metric r t) (Y.F K L r t) 1 > 0 ∧
    axialCurrent (K.metric r t) (Y.F K L r t) 1 > 0 ∧
    Y.energyRing K L r t > 0 := by
  obtain ⟨e, _, j, _⟩ := K.currents hr ht (Y.pr t) (Y.pt t) (L.Ω (Y.P t)) (L.H (Y.P t))
  have hb := hB.current_neg (h.positive ht)
  have hw := (hB.rotation (h.positive ht)).1
  rw [F, e, j, Y.energyRing_eq L hr ht]
  exact ⟨mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hw) hb) (h.pt_pos t ht),
    mul_pos (neg_pos.mpr hb) (h.pt_pos t ht),
    mul_pos (hB.energy_pos (h.positive ht)) (h.pt_pos t ht)⟩

theorem surface_pos (hr : K.rPlus < r) (hc : L.ContinuousLoads) (hB : SignedBoundary K q L)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a < b) :
    0 < Y.surfacePower K L r a b := by
  rw [(h.stress_integral hr hc ha hb hab.le).2]
  exact hB.band_pos (h.maps ha).1 (h.maps hb).2 (h.strictMono ha hb hab)
    (on_interval (L.energy_continuous hc) (h.maps ha) (h.maps hb))

/-- A change in radius or angular distribution preserves the flux of Killing
energy between the same two labels, for common loads. -/
theorem transport {Z : Slice} (hz : Z.Regular)
    {r' c e : ℝ} (hr : K.rPlus < r) (hr' : K.rPlus < r') (hc : L.ContinuousLoads)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a ≤ b)
    (hc' : c ∈ labels) (he : e ∈ labels) (hce : c ≤ e)
    (hl : Y.P a = Z.P c) (hu : Y.P b = Z.P e) :
    Y.surfacePower K L r a b = Z.surfacePower K L r' c e := by
  rw [(h.stress_integral hr hc ha hb hab).2, (hz.stress_integral hr' hc hc' he hce).2,
    hl, hu]

end Regular

end Slice

/-- Energy extraction interpreted as a true surface integral of the stress tensor. -/
theorem stress_energy_extraction {K : Spin} {q : Slopes} {L : Loads} {Y : Slice} {r : ℝ}
    (hr : K.rPlus < r) (hy : Y.Regular) (hc : L.ContinuousLoads)
    (hB : SignedBoundary K q L) :
    Y.surfaceFlux K L r 0 1 = 2 * Real.pi ∧
    Y.surfacePower K L r 0 1 =
      (∫ p in (0 : ℝ)..1, Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2)) ∧
    0 < Y.surfacePower K L r 0 1 ∧
    (∀ a ∈ labels, ∀ b ∈ labels, a < b → 0 < Y.surfacePower K L r a b) := by
  rw [hy.flux_cap K L r wall_mem, hy.wall, hy.power_hemisphere hr hc]
  exact ⟨mul_one _, hB.power_eq wall_mem, hB.powerN_pos hc,
    fun _ ha _ hb hab => hy.surface_pos hr hc hB ha hb hab⟩

end Kerr
