import KerrExtraction.Intervals

/-!
# Signed profiles and the extraction theorem

Regularity of the bulk magnetic field is not needed for the algebraic proof.
Here we impose the signed equations at positive labels only.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

/-- Profiles of the logarithmic end slopes. -/
structure Slopes where
  qo : ℝ → ℝ
  qi : ℝ → ℝ

/-- Rotation rate and the poloidal current function. -/
structure Loads where
  Ω : ℝ → ℝ
  H : ℝ → ℝ

namespace Loads

variable (L : Loads)

def energy (p : ℝ) : ℝ := density (L.Ω p) (L.H p)
def angular (p : ℝ) : ℝ := torque (L.H p)
def heat (K : Spin) (p : ℝ) : ℝ := K.omegaH * L.angular p - L.energy p

/-- Outward Killing power inside the flux surface p. -/
def power : ℝ → ℝ := cumulative L.energy
def powerN : ℝ := L.power 1

def ContinuousLoads : Prop :=
  ContinuousOn L.Ω labels ∧ ContinuousOn L.H labels

theorem energy_eq (p : ℝ) : L.energy p = L.Ω p * L.angular p := by
  unfold energy angular density torque
  ring

theorem heat_eq (K : Spin) (p : ℝ) :
    L.heat K p = (K.omegaH - L.Ω p) * L.angular p := by
  rw [heat, energy_eq, sub_mul]

theorem energy_continuous (h : L.ContinuousLoads) : ContinuousOn L.energy labels :=
  ((continuousOn_const.mul h.1).mul h.2 : ContinuousOn
    (fun x => -2 * Real.pi * L.Ω x * L.H x) labels)

theorem angular_continuous (h : L.ContinuousLoads) : ContinuousOn L.angular labels :=
  continuousOn_const.mul h.2

theorem heat_continuous (h : L.ContinuousLoads) (K : Spin) : ContinuousOn (L.heat K) labels :=
  (continuousOn_const.mul (L.angular_continuous h)).sub (L.energy_continuous h)

theorem energy_axis (h : L.H 0 = 0) : L.energy 0 = 0 := by
  simp [energy, density, h]

theorem power_deriv_axis (h : L.ContinuousLoads) (h0 : L.H 0 = 0) :
    HasDerivWithinAt L.power 0 labels 0 := by
  have h' := cumulative_hasDerivWithinAt (L.energy_continuous h) zero_label
  rw [L.energy_axis h0] at h'
  exact h'

end Loads

namespace Slopes

variable (q : Slopes)

/-- These conditions on the closed interval suffice for a continuous reconstruction. -/
structure Regular : Prop where
  outer : ContinuousOn q.qo labels
  inner : ContinuousOn q.qi labels
  outer_pos : ∀ p ∈ labels, 0 < q.qo p
  inner_pos : ∀ p ∈ labels, 0 < q.qi p

def loads (K : Spin) : Loads :=
  ⟨fun p => omega K (q.qo p) (q.qi p), fun p => hpol K p (q.qo p) (q.qi p)⟩

def weight (p : ℝ) : ℝ := q.qo p / (q.qo p + q.qi p) ^ 2

theorem weight_continuous (h : q.Regular) : ContinuousOn q.weight labels :=
  h.outer.div ((h.outer.add h.inner).pow 2)
    (fun p hp => pow_ne_zero _ (add_pos (h.outer_pos p hp) (h.inner_pos p hp)).ne')

theorem loads_continuous (h : q.Regular) (K : Spin) : (q.loads K).ContinuousLoads := by
  have hlam : ContinuousOn (fun p => lam (q.qo p) (q.qi p)) labels :=
    continuousOn_const.div (continuousOn_const.mul (h.outer.add h.inner))
      (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2)
        (add_pos (h.outer_pos p hp) (h.inner_pos p hp))).ne')
  exact ⟨(continuousOn_const.mul hlam).mul h.outer,
    (continuousOn_id.neg.mul continuousOn_const).mul hlam⟩

theorem loads_zero (K : Spin) : (q.loads K).H 0 = 0 := by
  simp [loads, hpol]

end Slopes

/-- The two end signs in positive flux labels. There is no assumption on Ω or H
at the pole and no power or energy inequality in the hypotheses. -/
structure SignedBoundary (K : Spin) (q : Slopes) (L : Loads) : Prop where
  outer_pos : ∀ p ∈ positiveLabels, 0 < q.qo p
  inner_pos : ∀ p ∈ positiveLabels, 0 < q.qi p
  signed : ∀ p ∈ positiveLabels, SignedAt K p (q.qo p) (q.qi p) (L.Ω p) (L.H p)

variable {K : Spin} {q : Slopes} {L : Loads} {p : ℝ}

theorem Slopes.Regular.signed (h : q.Regular) (K : Spin) :
    SignedBoundary K q (q.loads K) where
  outer_pos p hp := h.outer_pos p (Ioc_subset_Icc_self hp)
  inner_pos p hp := h.inner_pos p (Ioc_subset_Icc_self hp)
  signed p hp := reconstructed_signed K p (add_pos (h.outer_pos p (Ioc_subset_Icc_self hp))
    (h.inner_pos p (Ioc_subset_Icc_self hp))).ne'

namespace SignedBoundary

variable (h : SignedBoundary K q L)
include h

theorem rotation (hp : p ∈ positiveLabels) :
    0 < L.Ω p ∧ L.Ω p < K.omegaH :=
  (h.signed p hp).between hp.1 (h.outer_pos p hp) (h.inner_pos p hp)

theorem rotation_ratio (hp : p ∈ positiveLabels) :
    L.Ω p / K.omegaH = q.qo p / (q.qo p + q.qi p) :=
  (h.signed p hp).ratio hp.1.ne' (add_pos (h.outer_pos p hp) (h.inner_pos p hp)).ne'

theorem current_neg (hp : p ∈ positiveLabels) : L.H p < 0 :=
  (h.signed p hp).current_neg hp.1 (h.outer_pos p hp) (h.inner_pos p hp)

theorem energy_eq (hp : p ∈ positiveLabels) :
    L.energy p = slopeDensity K p (q.qo p) (q.qi p) :=
  (h.signed p hp).density_eq hp.1.ne' (add_pos (h.outer_pos p hp) (h.inner_pos p hp)).ne'

theorem energy_pos (hp : p ∈ positiveLabels) : 0 < L.energy p :=
  (h.signed p hp).density_pos hp.1 (h.outer_pos p hp) (h.inner_pos p hp)

theorem angular_pos (hp : p ∈ positiveLabels) : 0 < L.angular p :=
  (h.signed p hp).torque_pos hp.1 (h.outer_pos p hp) (h.inner_pos p hp)

theorem heat_pos (hp : p ∈ positiveLabels) : 0 < L.heat K p := by
  rw [Loads.heat_eq]
  exact mul_pos (sub_pos.mpr (h.rotation hp).2) (h.angular_pos hp)

/-- Integrability alone suffices for strict positivity on any nonempty label band. -/
theorem band_pos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hint : IntervalIntegrable L.energy volume a b) : 0 < ∫ x in a..b, L.energy x :=
  integral_strict_pos hint (fun _ hx => h.energy_pos (Ioo_subset_Ioc_self hx)) ha hb hab

theorem powerN_pos_of_integrable (hint : IntervalIntegrable L.energy volume 0 1) :
    0 < L.powerN :=
  h.band_pos le_rfl le_rfl zero_lt_one hint

theorem power_eq (hp : p ∈ labels) :
    L.power p = ∫ x in (0 : ℝ)..p, slopeDensity K x (q.qo x) (q.qi x) :=
  integral_congr_Ioc hp.1 fun _ hx => h.energy_eq ⟨hx.1, hx.2.trans hp.2⟩

theorem power_pos (hc : L.ContinuousLoads) (hp : p ∈ positiveLabels) : 0 < L.power p :=
  cumulative_strict_pos (L.energy_continuous hc)
    (fun _ hx => h.energy_pos (Ioo_subset_Ioc_self hx)) hp

theorem powerN_pos (hc : L.ContinuousLoads) : 0 < L.powerN :=
  h.power_pos hc wall_label

theorem power_strictMono (hc : L.ContinuousLoads) : StrictMonoOn L.power labels :=
  cumulative_strictMonoOn (L.energy_continuous hc)
    (fun _ hx => h.energy_pos (Ioo_subset_Ioc_self hx))

theorem power_derivative (hc : L.ContinuousLoads) (hp : p ∈ positiveLabels) :
    HasDerivWithinAt L.power (slopeDensity K p (q.qo p) (q.qi p)) labels p := by
  rw [← h.energy_eq hp]
  exact cumulative_hasDerivWithinAt (L.energy_continuous hc) (Ioc_subset_Icc_self hp)

theorem power_deriv_pos (hc : L.ContinuousLoads) (hp : p ∈ positiveLabels) :
    0 < derivWithin L.power labels p := by
  rw [Loads.power, cumulative_derivWithin (L.energy_continuous hc) (Ioc_subset_Icc_self hp)]
  exact h.energy_pos hp

theorem power_derivative_interior (hc : L.ContinuousLoads) (hp : p ∈ interior) :
    HasDerivAt L.power (slopeDensity K p (q.qo p) (q.qi p)) p :=
  (h.power_derivative hc (Ioo_subset_Ioc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)

end SignedBoundary

/-- Main theorem with the signed equations taken as the boundary condition. -/
theorem energy_extraction (h : SignedBoundary K q L) (hc : L.ContinuousLoads) :
    (∀ p ∈ positiveLabels,
      0 < L.Ω p ∧ L.Ω p < K.omegaH ∧ L.H p < 0 ∧
      L.Ω p / K.omegaH = q.qo p / (q.qo p + q.qi p) ∧
      HasDerivWithinAt L.power (-2 * Real.pi * L.Ω p * L.H p) labels p ∧
      -2 * Real.pi * L.Ω p * L.H p =
        Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2) ∧
      0 < derivWithin L.power labels p) ∧
    StrictMonoOn L.power labels ∧
    L.powerN = (∫ p in (0 : ℝ)..1,
      Real.pi * K.b * p * q.qo p / (2 * (q.qo p + q.qi p)^2)) ∧
    0 < L.powerN := by
  refine ⟨?_, h.power_strictMono hc, h.power_eq wall_mem, h.powerN_pos hc⟩
  intro p hp
  exact ⟨(h.rotation hp).1, (h.rotation hp).2, h.current_neg hp, h.rotation_ratio hp,
    cumulative_hasDerivWithinAt (L.energy_continuous hc) (Ioc_subset_Icc_self hp),
    h.energy_eq hp, h.power_deriv_pos hc hp⟩

end Kerr
