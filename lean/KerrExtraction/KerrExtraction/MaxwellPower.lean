import KerrExtraction.MaxwellEnds
import KerrExtraction.Cap

/-!
# Force-free energy extraction from the field components

Both the power and the magnetic flux are defined here by direct integration
of the input field. The sign of the current, the rotation rate and the load
dependence are consequences of the equations and regularity.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x a b p t : ℝ}

def ring (K : Spin) (F : Tensor) (x t : ℝ) : ℝ :=
  ∫ _φ in (0:ℝ)..(2 * Real.pi), energyCurrent (blMetric K (x,t)) (F (x,t)) 1

def surface (K : Spin) (F : Tensor) (x a b : ℝ) := ∫ t in a..b, ring K F x t

def capPower (K : Spin) (Y : ℝ → Slice) (F : Tensor) (x p : ℝ) :=
  surface K F x 0 ((Y x).angle p)

def capFlux (Y : ℝ → Slice) (F : Tensor) (x p : ℝ) :=
  ∫ t in (0:ℝ)..((Y x).angle p), ∫ _φ in (0:ℝ)..(2 * Real.pi), F (x,t) 2 3

def powerByFlux (K : Spin) (Y : ℝ → Slice) (F : Tensor) (x : ℝ) :=
  capPower K Y F x ∘ labelOfFlux

namespace Solution

variable (h : Solution K Y F)
include h

theorem ring_eq (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    ring K F x t = (loads K Y F).energy ((Y x).P t) * (Y x).pt t := by
  rw [ring, h.representation hx ht]
  exact (Y x).energyRing_eq (loads K Y F) (K.radius_ext hx) ht

theorem capFlux_eq (hx : x ∈ interior) (hp : p ∈ labels) :
    capFlux Y F x p = magneticFlux p := by
  have hy := h.slices _ hx
  have ht := hy.angle_mem hp
  refine Eq.trans ?_ (hy.cap_flux K (loads K Y F) (K.radius x) hp)
  apply integral_congr_Ioc ht.1
  intro t hu
  have ht' : t ∈ positiveLabels := ⟨hu.1,hu.2.trans ht.2⟩
  rw [h.representation hx ht']
  rfl

end Solution

namespace Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem surface_integral (hx : x ∈ interior) (ha : a ∈ labels) (hb : b ∈ labels)
    (hab : a ≤ b) :
    IntervalIntegrable (ring K F x) volume a b ∧
      surface K F x a b = ∫ p in (Y x).P a..(Y x).P b, (loads K Y F).energy p :=
  (h.slices _ hx).integrate h.continuous_energy (fun _ ht => h.ring_eq hx ht) ha hb hab

theorem cap_eq (hx : x ∈ interior) :
    EqOn (capPower K Y F x) (loads K Y F).power labels := by
  intro p hp
  have hy := h.slices _ hx
  have ht := hy.angle_mem hp
  rw [capPower, (h.surface_integral hx zero_label ht ht.1).2, hy.axis, hy.label_angle hp]
  rfl

theorem transport {y : ℝ} (hx : x ∈ interior) (hy : y ∈ interior) (hp : p ∈ labels) :
    capPower K Y F x p = capPower K Y F y p :=
  (h.cap_eq hx hp).trans (h.cap_eq hy hp).symm

theorem cap_derivative (hx : x ∈ interior) (hp : p ∈ labels) :
    HasDerivWithinAt (capPower K Y F x) ((loads K Y F).energy p) labels p :=
  (cumulative_hasDerivWithinAt h.continuous_energy hp).congr_of_mem
    (fun _ hu => h.cap_eq hx hu) hp

theorem cap_derivative_open (hx : x ∈ interior) (hp : p ∈ interior) :
    HasDerivAt (capPower K Y F x)
      (slopeDensity K p ((endSlopes K Y).qo p) ((endSlopes K Y).qi p)) p := by
  rw [← h.signed.energy_eq (Ioo_subset_Ioc_self hp)]
  exact (h.cap_derivative hx (Ioo_subset_Icc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)

theorem cap_derivative_axis (hx : x ∈ interior) :
    HasDerivWithinAt (capPower K Y F x) 0 labels 0 := by
  have hd := h.cap_derivative hx zero_label
  rwa [Loads.energy_axis _ h.current_axis] at hd

theorem physical_derivative (hx : x ∈ interior) (hp : p ∈ labels) :
    HasDerivWithinAt (powerByFlux K Y F x)
      (-(loads K Y F).Ω p * (loads K Y F).H p) fluxes (magneticFlux p) := by
  have hd : HasDerivAt labelOfFlux (1 / (2 * Real.pi)) (magneticFlux p) :=
    (hasDerivAt_id' _).div_const _
  have hc := h.cap_derivative hx (label_maps (flux_maps hp))
  have he := hc.comp (magneticFlux p) hd.hasDerivWithinAt label_maps
  rw [label_of_flux] at he
  convert he using 1
  unfold Loads.energy density
  have hn := Real.pi_pos.ne'
  field_simp

theorem surface_pos (hx : x ∈ interior)
    (ha : a ∈ labels) (hb : b ∈ labels) (hab : a < b) : 0 < surface K F x a b := by
  have hy := h.slices _ hx
  rw [(h.surface_integral hx ha hb hab.le).2]
  exact h.signed.band_pos (hy.maps ha).1 (hy.maps hb).2 (hy.strictMono ha hb hab)
    (on_interval h.continuous_energy (hy.maps ha) (hy.maps hb))

theorem cap_strictMono (hx : x ∈ interior) : StrictMonoOn (capPower K Y F x) labels := by
  intro a ha b hb hab
  rw [h.cap_eq hx ha, h.cap_eq hx hb]
  exact cumulative_strictMonoOn h.continuous_energy
    (fun _ hu => h.signed.energy_pos (Ioo_subset_Ioc_self hu)) ha hb hab

theorem total_eq (hx : x ∈ interior) :
    surface K F x 0 1 = (loads K Y F).powerN := by
  have hy := h.slices _ hx
  rw [(h.surface_integral hx zero_label wall_mem zero_le_one).2, hy.axis, hy.wall]
  rfl

end Magnetosphere

/-- Main force-free theorem. The inputs are the field, a normalized flux map,
the Kerr spin and regularity in the prescribed charts. All loads, end slopes,
current signs and stress integrals are derived. -/
theorem force_free_extraction (h : Magnetosphere K Y F) (hx : x ∈ interior) :
    let q := endSlopes K Y
    let L := loads K Y F
    let E := capPower K Y F x
    (∀ p ∈ positiveLabels,
      0 < q.qo p ∧ 0 < q.qi p ∧
      L.Ω p = K.d * lam (q.qo p) (q.qi p) * q.qo p ∧
      L.H p = -p * K.d * lam (q.qo p) (q.qi p) ∧
      L.Ω p / K.omegaH = q.qo p / (q.qo p + q.qi p) ∧
      0 < L.Ω p ∧ L.Ω p < K.omegaH ∧ L.H p < 0 ∧
      capFlux Y F x p = 2 * Real.pi * p ∧
      HasDerivWithinAt E (-2 * Real.pi * L.Ω p * L.H p) labels p ∧
      derivWithin E labels p = Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2) ∧
      0 < derivWithin E labels p) ∧
    HasDerivWithinAt E 0 labels 0 ∧
    StrictMonoOn E labels ∧
    IntervalIntegrable (ring K F x) volume 0 1 ∧
    surface K F x 0 1 =
      (∫ p in (0:ℝ)..1, Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2)) ∧
    0 < surface K F x 0 1 := by
  refine ⟨?_, h.cap_derivative_axis hx, h.cap_strictMono hx,
    (h.surface_integral hx zero_label wall_mem zero_le_one).1,
    (h.total_eq hx).trans (h.signed.power_eq wall_mem),
    h.surface_pos hx zero_label wall_mem zero_lt_one⟩
  intro p hp
  have hm := Ioc_subset_Icc_self hp
  have ho := h.signed.outer_pos p hp
  have hi := h.signed.inner_pos p hp
  have he := extraction_at hp.1 ho hi (h.signed.signed p hp)
  have hd := h.cap_derivative hx hm
  refine ⟨ho, hi, he.1, he.2.1, h.signed.rotation_ratio hp, (h.signed.rotation hp).1,
    (h.signed.rotation hp).2, h.signed.current_neg hp, h.capFlux_eq hx hm, hd, ?_⟩
  rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one p hm)]
  exact ⟨h.signed.energy_eq hp, h.signed.energy_pos hp⟩

end Kerr.EM

