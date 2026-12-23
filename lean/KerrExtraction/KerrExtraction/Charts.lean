import KerrExtraction.Compact
import KerrExtraction.Stress

/-!
# The two null-coordinate changes

Let dTε = dT + ε R dr/Δ and dφε = dφ + ε a dr/Δ.
Use ε = +1 at the future horizon and ε = −1 at future null infinity.
Rows of each Jacobian give the old differentials in the new coordinates.
Only exterior points are used to compute a change of basis.
-/

noncomputable section

open Matrix

namespace Kerr

/-- Pullback of a covariant rank-two tensor by a Jacobian. -/
def pull (J F : Mat) : Mat := Jᵀ * F * J

theorem pull_mul (J L F : Mat) : pull (J * L) F = pull L (pull J F) := by
  simp only [pull, Matrix.transpose_mul, Matrix.mul_assoc]

def radialScale (u : ℝ) : Mat :=
  !![1, 0, 0, 0;
     0, u, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem pull_scale_xt (u : ℝ) (F : Mat) :
    pull (radialScale u) F 1 2 = u * F 1 2 := by
  simp [pull, Matrix.mul_apply, Fin.sum_univ_four, radialScale]

namespace Spin

variable (K : Spin)

def shift (ε r : ℝ) : Mat :=
  !![1, -ε * K.R r / K.delta r, 0, 0;
     0, 1,                       0, 0;
     0, 0,                       1, 0;
     0, -ε * K.a / K.delta r,   0, 1]

theorem shift_inverse (ε r : ℝ) : (K.shift ε r)⁻¹ = K.shift (-ε) r := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

def jacobian (ε x : ℝ) : Mat :=
  K.shift ε (K.radius x) * radialScale (K.drdx x)

/-- Null chart with r unchanged. The shift mixes neither angular nor radial
flux derivatives into the other, except through the single component U. -/
theorem pull_form (ε r pr pt Ω U : ℝ) :
    pull (K.shift ε r) (form pr pt Ω U) =
      form pr pt Ω (U + ε * (K.a - Ω * K.R r) / K.delta r * pt) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pull, Matrix.mul_apply, Fin.sum_univ_four, shift, form_entries] <;> ring

/-- The polynomial numerator left after clearing coordinate singularities. -/
def residue (ε x t pt Ω H : ℝ) : ℝ :=
  K.Z x t * H + ε * (K.spinTerm x - Ω * K.B x) * s t * pt

theorem pull_field_xt (ε x t pr pt Ω H : ℝ) :
    pull (K.jacobian ε x) (K.field (K.radius x) t pr pt Ω H) 1 2 =
      K.drdx x * (K.sigma (K.radius x) t * H / (K.delta (K.radius x) * s t) +
        ε * (K.a - Ω * K.R (K.radius x)) / K.delta (K.radius x) * pt) := by
  rw [jacobian, pull_mul, pull_scale_xt, field, pull_form, form_entries]
  rfl

theorem cleared {x t : ℝ} (hx : x ∈ interior) (ht : t ∈ positiveLabels)
    (ε pr pt Ω H : ℝ) :
    pull (K.jacobian ε x) (K.field (K.radius x) t pr pt Ω H) 1 2 *
      (x^2 * K.A x * s t) = -K.rPlus * K.residue ε x t pt Ω H := by
  rw [K.pull_field_xt, K.scale_sigma hx.1, K.scale_delta hx.1,
    K.scale_R hx.1, K.scale_spin hx.1, drdx, residue]
  have hA := (K.A_pos hx).ne'
  have hs := (s_pos ht).ne'
  have hr := (K.radius_pos (Set.Ioo_subset_Ioc_self hx)).ne'
  have hn := hx.1.ne'
  field_simp

end Spin
end Kerr

