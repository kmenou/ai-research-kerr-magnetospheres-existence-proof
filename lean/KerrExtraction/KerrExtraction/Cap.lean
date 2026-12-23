import KerrExtraction.Reconstruction

/-!
# Differentiating the stress-energy integral itself

The flux label p is Aφ with the specified normalization. The cap's magnetic
flux Ψ is 2π p. This distinction changes the power derivative by 2π.
-/

noncomputable section

open Set

namespace Kerr

abbrev fluxes := Icc (0 : ℝ) (2 * Real.pi)

def labelOfFlux (Ψ : ℝ) : ℝ := Ψ / (2 * Real.pi)

theorem turn_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos

theorem label_of_flux (p : ℝ) : labelOfFlux (magneticFlux p) = p :=
  mul_div_cancel_left₀ _ turn_pos.ne'

theorem flux_of_label (Ψ : ℝ) : magneticFlux (labelOfFlux Ψ) = Ψ :=
  mul_div_cancel₀ _ turn_pos.ne'

theorem flux_maps : MapsTo magneticFlux labels fluxes :=
  fun _ hp => ⟨mul_nonneg turn_pos.le hp.1, mul_le_of_le_one_right turn_pos.le hp.2⟩

theorem label_maps : MapsTo labelOfFlux fluxes labels :=
  fun _ h => ⟨div_nonneg h.1 turn_pos.le, (div_le_one turn_pos).mpr h.2⟩

namespace Slice

def cap (Y : Slice) (K : Spin) (L : Loads) (r p : ℝ) : ℝ :=
  Y.surfacePower K L r 0 (Y.angle p)

def powerByFlux (Y : Slice) (K : Spin) (L : Loads) (r : ℝ) :=
  Y.cap K L r ∘ labelOfFlux

namespace Regular

variable {K : Spin} {q : Slopes} {L : Loads} {Y : Slice} {r p : ℝ} (h : Y.Regular)
include h

theorem cap_flux (K : Spin) (L : Loads) (r : ℝ) (hp : p ∈ labels) :
    Y.surfaceFlux K L r 0 (Y.angle p) = 2 * Real.pi * p := by
  rw [h.flux_cap K L r (h.angle_mem hp), h.label_angle hp, magneticFlux]

theorem cap_eq (hr : K.rPlus < r) (hc : L.ContinuousLoads) :
    EqOn (Y.cap K L r) L.power labels := by
  intro p hp
  rw [cap, h.power_cap hr hc (h.angle_mem hp), h.label_angle hp]

theorem cap_strictMono (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (hb : SignedBoundary K q L) : StrictMonoOn (Y.cap K L r) labels := by
  intro p hp z hz hpz
  rw [h.cap_eq hr hc hp, h.cap_eq hr hc hz]
  exact hb.power_strictMono hc hp hz hpz

theorem cap_derivative (hr : K.rPlus < r) (hc : L.ContinuousLoads) (hp : p ∈ labels) :
    HasDerivWithinAt (Y.cap K L r) (-2 * Real.pi * L.Ω p * L.H p) labels p :=
  (cumulative_hasDerivWithinAt (L.energy_continuous hc) hp).congr
    (fun _ hx => h.cap_eq hr hc hx) (h.cap_eq hr hc hp)

theorem cap_derivative_interior (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (hb : SignedBoundary K q L) (hp : p ∈ interior) :
    HasDerivAt (Y.cap K L r) (slopeDensity K p (q.qo p) (q.qi p)) p := by
  rw [← hb.energy_eq (Ioo_subset_Ioc_self hp)]
  exact (h.cap_derivative hr hc (Ioo_subset_Icc_self hp)).hasDerivAt
    (Icc_mem_nhds hp.1 hp.2)

theorem cap_deriv (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (hb : SignedBoundary K q L) (hp : p ∈ positiveLabels) :
    derivWithin (Y.cap K L r) labels p = slopeDensity K p (q.qo p) (q.qi p) ∧
    0 < derivWithin (Y.cap K L r) labels p := by
  have hm := Ioc_subset_Icc_self hp
  rw [(h.cap_derivative hr hc hm).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hm)]
  exact ⟨hb.energy_eq hp, hb.energy_pos hp⟩

/-- In magnetic flux units the derivative is −ΩH. -/
theorem flux_derivative (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (hp : p ∈ labels) :
    HasDerivWithinAt (Y.powerByFlux K L r) (-L.Ω p * L.H p) fluxes (magneticFlux p) := by
  have hd : HasDerivAt labelOfFlux (1 / (2 * Real.pi)) (magneticFlux p) :=
    (hasDerivAt_id' _).div_const _
  have he := h.cap_derivative hr hc (label_maps (flux_maps hp))
  have he' := he.comp (magneticFlux p) hd.hasDerivWithinAt label_maps
  rw [label_of_flux] at he'
  convert he' using 1
  have hn := Real.pi_pos.ne'
  field_simp

theorem flux_deriv_pos (hr : K.rPlus < r) (hc : L.ContinuousLoads)
    (hb : SignedBoundary K q L) (hp : p ∈ positiveLabels) :
    0 < derivWithin (Y.powerByFlux K L r) fluxes (magneticFlux p) := by
  have hm := Ioc_subset_Icc_self hp
  rw [(h.flux_derivative hr hc hm).derivWithin (uniqueDiffOn_Icc turn_pos _ (flux_maps hm))]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hb.rotation hp).1) (hb.current_neg hp)

end Regular
end Slice

/-- The main geometric version. The q's are computed from D, and the cap
function is defined as the integral of −√(−g) Tʳ_T, with its upper limit set by p.
No hypothesis about a sign of Ω, H, power or the two q's is needed. -/
theorem extraction_from_regular_ends {K : Spin} {Y : ℝ → Slice} {L : Loads}
    (h : RegularEnds K Y L) {x : ℝ} (hx : x ∈ interior) :
    let q := endSlopes K Y
    let r := K.radius x
    let E := (Y x).cap K L r
    (∀ p ∈ positiveLabels,
      0 < q.qo p ∧ 0 < q.qi p ∧
      L.Ω p = K.d * lam (q.qo p) (q.qi p) * q.qo p ∧
      L.H p = -p * K.d * lam (q.qo p) (q.qi p) ∧
      0 < L.Ω p ∧ L.Ω p < K.omegaH ∧ L.H p < 0 ∧
      L.Ω p / K.omegaH = q.qo p / (q.qo p + q.qi p) ∧
      (Y x).surfaceFlux K L r 0 ((Y x).angle p) = 2 * Real.pi * p ∧
      HasDerivWithinAt E (-2 * Real.pi * L.Ω p * L.H p) labels p ∧
      derivWithin E labels p =
        Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2) ∧
      0 < derivWithin E labels p) ∧
    StrictMonoOn E labels ∧
    (Y x).surfacePower K L r 0 1 =
      (∫ p in (0 : ℝ)..1, Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2)) ∧
    0 < (Y x).surfacePower K L r 0 1 := by
  have hy := h.slices x (Ioo_subset_Icc_self hx)
  have hb := h.signed
  have hr := K.radius_ext hx
  have hi := stress_energy_extraction hr hy h.loads hb
  refine ⟨?_, hy.cap_strictMono hr h.loads hb, hi.2.1, hi.2.2.1⟩
  intro p hp
  have ho := hb.outer_pos p hp
  have he := hb.inner_pos p hp
  have ht := extraction_at hp.1 ho he (hb.signed p hp)
  have hm := Ioc_subset_Icc_self hp
  exact ⟨ho, he, ht.1, ht.2.1, (hb.rotation hp).1, (hb.rotation hp).2,
    hb.current_neg hp, hb.rotation_ratio hp, hy.cap_flux K L _ hm,
    hy.cap_derivative hr h.loads hm, hy.cap_deriv hr h.loads hb hp⟩

end Kerr

