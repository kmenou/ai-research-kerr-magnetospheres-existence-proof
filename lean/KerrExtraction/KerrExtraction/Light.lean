import KerrExtraction.FirstIntegrals

/-!
# The Kerr light factor and densitized field components

The stream equation has scalar principal coefficient equal to minus the
squared norm of the co-rotating Killing vector. The chosen sign is positive
in its timelike region. The orbit norm requires no division by Δ.
-/

noncomputable section

open Set Matrix

namespace Kerr.Spin

variable (K : Spin)

def light (r t Ω : ℝ) :=
  -(K.gTT r t + 2*Ω*K.gTφ r t + Ω^2*K.gφφ r t)

def orbit (r t Ω : ℝ) := K.gTφ r t + Ω * K.gφφ r t

theorem light_norm (r t Ω : ℝ) :
    let u : Index → ℝ := ![1, 0, 0, Ω]
    K.light r t Ω = -(∑ i, ∑ j, u i * K.metric r t i j * u j) := by
  simp [light, metric, circular, Fin.sum_univ_four]
  ring

theorem light_formula {r : ℝ} (hr : 0 < r) (t Ω : ℝ) :
    K.light r t Ω = (K.delta r * (1 - K.a * Ω * s t)^2 -
      s t * (K.a - K.R r * Ω)^2) / K.sigma r t := by
  have hσ := (K.sigma_pos hr t).ne'
  unfold light gTT gTφ gφφ
  field_simp
  unfold sigma delta
  ring

theorem light_omega (r t Ω : ℝ) :
    HasDerivAt (K.light r t) (-2 * K.orbit r t Ω) Ω := by
  have hw := hasDerivAt_id' Ω
  have h := (((hw.const_mul 2).mul_const (K.gTφ r t)).const_add (K.gTT r t) |>.fun_add
    ((hw.pow 2).mul_const (K.gφφ r t))).neg
  convert h using 1
  unfold orbit
  ring

/-- Four identities used in the pointwise Maxwell-to-stream reduction. -/
theorem densitize_killing {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ positiveLabels)
    (pr pt Ω H : ℝ) :
    let G := K.densitize r t (K.field r t pr pt Ω H)
    s t * G 0 1 = -K.orbit r t Ω * pr ∧
    K.delta r * G 0 2 = -K.orbit r t Ω * pt ∧
    s t * (Ω * G 0 1 - G 3 1) = K.light r t Ω * pr ∧
    K.delta r * (Ω * G 0 2 - G 3 2) = K.light r t Ω * pt := by
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  have hΔ := (K.delta_pos hr).ne'
  have hs := (s_pos ht).ne'
  simp only [densitize, K.volume_factor hr ht, Matrix.smul_apply, smul_eq_mul, raiseBoth,
    K.inv_metric hr ht, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  simp [circular, field, form_entries, light, orbit]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end Kerr.Spin
