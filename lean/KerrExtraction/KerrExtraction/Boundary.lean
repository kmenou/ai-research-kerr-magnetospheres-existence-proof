import KerrExtraction.Spin

/-!
# Signed boundary data at one label

The signs are imposed as two *linear* equations. The load formulas,
their uniqueness, and their signs are conclusions. No stream equation
or slow-rotation approximation occurs in these arguments.
-/

noncomputable section

namespace Kerr

/-- One flux label p, two end slopes qo and qi, angular velocity Ω,
and current function H (the poloidal current divided by 2π). -/
structure SignedAt (K : Spin) (p qo qi Ω H : ℝ) : Prop where
  outgoing : qo * H + p * Ω = 0
  future : qi * H + p * (K.omegaH - Ω) = 0

/-- The factor called λ in the manuscript. -/
def lam (qo qi : ℝ) : ℝ := 1 / (2 * (qo + qi))

def omega (K : Spin) (qo qi : ℝ) : ℝ := K.d * lam qo qi * qo
def hpol (K : Spin) (p qo qi : ℝ) : ℝ := -p * K.d * lam qo qi

/-- Energy flux per unit p after azimuthal integration.
The stress-energy calculation proves this normalization separately. -/
def density (Ω H : ℝ) : ℝ := -2 * Real.pi * Ω * H

/-- Axial angular momentum flux per unit p. -/
def torque (H : ℝ) : ℝ := -2 * Real.pi * H

/-- The expression depending only on the spin, label and two end slopes. -/
def slopeDensity (K : Spin) (p qo qi : ℝ) : ℝ :=
  Real.pi * K.b * p * qo / (2 * (qo + qi) ^ 2)

variable {K : Spin} {p qo qi Ω H : ℝ}

theorem lam_pos (ho : 0 < qo) (hi : 0 < qi) : 0 < lam qo qi := by
  unfold lam
  positivity

theorem reconstructed_signed (K : Spin) (p : ℝ) (hs : qo + qi ≠ 0) :
    SignedAt K p qo qi (omega K qo qi) (hpol K p qo qi) := by
  constructor <;> unfold hpol omega lam
  · ring
  · unfold Spin.omegaH
    field_simp
    ring

namespace SignedAt

theorem balance (h : SignedAt K p qo qi Ω H) :
    (qo + qi) * H = -p * K.omegaH := by
  linarith only [h.outgoing, h.future]

theorem current_eq (h : SignedAt K p qo qi Ω H) (hs : qo + qi ≠ 0) :
    H = hpol K p qo qi := by
  apply mul_left_cancel₀ hs
  rw [h.balance]
  unfold hpol lam Spin.omegaH
  field_simp

theorem omega_eq (h : SignedAt K p qo qi Ω H) (hp : p ≠ 0) (hs : qo + qi ≠ 0) :
    Ω = omega K qo qi := by
  have h₁ := h.outgoing
  rw [h.current_eq hs] at h₁
  have h₂ := (reconstructed_signed K p hs).outgoing
  exact mul_left_cancel₀ hp (by linarith only [h₁, h₂] : p * Ω = p * omega K qo qi)

theorem ratio (h : SignedAt K p qo qi Ω H) (hp : p ≠ 0) (hs : qo + qi ≠ 0) :
    Ω / K.omegaH = qo / (qo + qi) := by
  rw [h.omega_eq hp hs]
  unfold omega lam Spin.omegaH
  have hd := K.d_pos.ne'
  field_simp

theorem between (h : SignedAt K p qo qi Ω H) (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi) :
    0 < Ω ∧ Ω < K.omegaH := by
  have hs := add_pos ho hi
  have r := h.ratio hp.ne' hs.ne'
  refine ⟨?_, (div_lt_one K.omegaH_pos).mp ?_⟩
  · rw [h.omega_eq hp.ne' hs.ne']
    exact mul_pos (mul_pos K.d_pos (lam_pos ho hi)) ho
  · rw [r]
    exact (div_lt_one hs).mpr (lt_add_of_pos_right _ hi)

theorem current_neg (h : SignedAt K p qo qi Ω H) (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi) :
    H < 0 := by
  rw [h.current_eq (add_pos ho hi).ne']
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) K.d_pos)
    (lam_pos ho hi)

theorem torque_pos (h : SignedAt K p qo qi Ω H) (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi) :
    0 < torque H :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
    (h.current_neg hp ho hi)

theorem density_eq (h : SignedAt K p qo qi Ω H) (hp : p ≠ 0) (hs : qo + qi ≠ 0) :
    density Ω H = slopeDensity K p qo qi := by
  rw [h.omega_eq hp hs, h.current_eq hs]
  unfold density slopeDensity omega hpol lam Spin.b
  field_simp

theorem density_pos (h : SignedAt K p qo qi Ω H) (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi) :
    0 < density Ω H := by
  rw [h.density_eq hp.ne' (add_pos ho hi).ne']
  have hb := K.b_pos
  have hπ := Real.pi_pos
  unfold slopeDensity
  positivity

end SignedAt

theorem unique_loads (K : Spin) (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi) :
    ∃! z : ℝ × ℝ, SignedAt K p qo qi z.1 z.2 := by
  have hs := (add_pos ho hi).ne'
  refine ⟨(omega K qo qi, hpol K p qo qi), reconstructed_signed K p hs, ?_⟩
  exact fun _ h => Prod.ext (h.omega_eq hp.ne' hs) (h.current_eq hs)

/-- The pointwise energy extraction theorem in the variables of §1. -/
theorem extraction_at (hp : 0 < p) (ho : 0 < qo) (hi : 0 < qi)
    (h : SignedAt K p qo qi Ω H) :
    Ω = K.d * lam qo qi * qo ∧ H = -p * K.d * lam qo qi ∧
    Ω / K.omegaH = qo / (qo + qi) ∧ 0 < Ω ∧ Ω < K.omegaH ∧ H < 0 ∧
    -2 * Real.pi * Ω * H = Real.pi * K.b * p * qo / (2 * (qo + qi)^2) ∧
    0 < -2 * Real.pi * Ω * H := by
  have hs := (add_pos ho hi).ne'
  have hb := h.between hp ho hi
  exact ⟨h.omega_eq hp.ne' hs, h.current_eq hs, h.ratio hp.ne' hs, hb.1, hb.2,
    h.current_neg hp ho hi, h.density_eq hp.ne' hs, h.density_pos hp ho hi⟩

/-- At the axis the signed equations determine the current, not the rotation rate. -/
theorem signed_axis_iff (K : Spin) (Ω H : ℝ) (ho : 0 < qo) (qi : ℝ) :
    SignedAt K 0 qo qi Ω H ↔ H = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp (by simpa using h.outgoing : qo * H = 0)).resolve_left ho.ne'
  · intro h
    subst H
    constructor <;> simp

end Kerr
