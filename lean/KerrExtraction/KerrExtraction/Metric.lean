import KerrExtraction.Spin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# The exterior Kerr metric

Coordinate order is (T, r, t, φ) with t = 1 − cos θ. Both the determinant
and the inverse below are computed using mathlib's matrix operations.
-/

noncomputable section

open Matrix

namespace Kerr

abbrev Index := Fin 4
abbrev Mat := Matrix Index Index ℝ

/-- Circular metric with a time-azimuth block and diagonal orbit space. -/
def circular (A B C D E : ℝ) : Mat :=
  !![A, 0, 0, B;
     0, D, 0, 0;
     0, 0, E, 0;
     B, 0, 0, C]

namespace circular

theorem symmetric (A B C D E : ℝ) :
    (circular A B C D E)ᵀ = circular A B C D E := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det (A B C D E : ℝ) :
    (circular A B C D E).det = (A * C - B ^ 2) * D * E := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [circular, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem inv {A B C D E : ℝ} (h : A * C - B ^ 2 ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
    (circular A B C D E)⁻¹ =
      circular (C / (A*C - B^2)) (-B / (A*C - B^2)) (A / (A*C - B^2)) D⁻¹ E⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, circular, hD, hE]
  all_goals field_simp
  all_goals ring

end circular

namespace Spin

variable (K : Spin)

/-- The coordinate components of the mass-one Kerr metric of signature (−,+,+,+). -/
def gTT (r t : ℝ) : ℝ := -1 + 2*r / K.sigma r t
def gTφ (r t : ℝ) : ℝ := -2*K.a*r*s t / K.sigma r t
def gφφ (r t : ℝ) : ℝ := s t * (K.R r + 2*K.a^2*r*s t / K.sigma r t)

def metric (r t : ℝ) : Mat :=
  circular (K.gTT r t) (K.gTφ r t) (K.gφφ r t)
    (K.sigma r t / K.delta r) (K.sigma r t / s t)

theorem metric_symmetric (r t : ℝ) : (K.metric r t)ᵀ = K.metric r t :=
  circular.symmetric _ _ _ _ _

theorem block_det {r : ℝ} (hr : 0 < r) (t : ℝ) :
    K.gTT r t * K.gφφ r t - K.gTφ r t ^ 2 = -K.delta r * s t := by
  have hσ := (K.sigma_pos hr t).ne'
  unfold gTT gφφ gTφ
  field_simp
  unfold sigma delta
  ring

theorem det_metric {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (K.metric r t).det = -(K.sigma r t ^ 2) := by
  have hΔ := (K.delta_pos hr).ne'
  have hs := (s_pos ht).ne'
  rw [metric, circular.det, K.block_det (K.rPlus_pos.trans hr)]
  field_simp

/-- The angular Jacobian is already included by the coordinate choice t. -/
theorem volume_factor {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Real.sqrt (-(K.metric r t).det) = K.sigma r t := by
  rw [K.det_metric hr ht, neg_neg, Real.sqrt_sq (K.sigma_pos (K.rPlus_pos.trans hr) t).le]

theorem inv_metric {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (K.metric r t)⁻¹ =
      circular (K.gφφ r t / (-K.delta r * s t))
        (-K.gTφ r t / (-K.delta r * s t))
        (K.gTT r t / (-K.delta r * s t))
        (K.delta r / K.sigma r t) (s t / K.sigma r t) := by
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  have hΔ := (K.delta_pos hr).ne'
  have hs := (s_pos ht).ne'
  have hb := K.block_det (K.rPlus_pos.trans hr) t
  have h : K.gTT r t * K.gφφ r t - K.gTφ r t ^ 2 ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (neg_ne_zero.mpr hΔ) hs
  rw [metric, circular.inv h (div_ne_zero hσ hΔ) (div_ne_zero hσ hs), hb,
    inv_div, inv_div]

end Spin

end Kerr
