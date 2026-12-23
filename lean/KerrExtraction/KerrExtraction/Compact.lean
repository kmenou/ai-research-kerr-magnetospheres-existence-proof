import KerrExtraction.Intervals

/-!
# Compact inverse radius

Use x = r₊/r to place the two radial ends at zero and one. A, B, Z and
spinTerm stand for Δ/r², R/r², Σ/r² and a/r², respectively. These are
polynomials, with no division by x or the horizon gap.
-/

noncomputable section

namespace Kerr.Spin

variable (K : Spin)

def radius (x : ℝ) := K.rPlus / x
def drdx (x : ℝ) := -K.rPlus / x^2
def A (x : ℝ) := (1 - x) * (1 - K.b * x)
def B (x : ℝ) := 1 + K.b * x^2
def Z (x t : ℝ) := K.B x - K.b * x^2 * s t
def spinTerm (x : ℝ) := K.a / K.rPlus^2 * x^2
def betac (x : ℝ) := K.b * x^2 / K.B x

theorem radius_ext {x : ℝ} (hx : x ∈ interior) : K.rPlus < K.radius x :=
  (lt_div_iff₀ hx.1).mpr (mul_lt_of_lt_one_right K.rPlus_pos hx.2)

theorem radius_pos {x : ℝ} (hx : x ∈ positiveLabels) : 0 < K.radius x :=
  div_pos K.rPlus_pos hx.1

theorem radius_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt K.radius (K.drdx x) x := by
  simpa [radius, drdx] using
    ((hasDerivAt_const x K.rPlus).fun_div (hasDerivAt_id' x) hx.ne')

@[simp] theorem radius_one : K.radius 1 = K.rPlus := div_one _

@[simp] theorem A_zero : K.A 0 = 1 := by simp [A]

@[simp] theorem A_one : K.A 1 = 0 := by simp [A]

@[simp] theorem B_zero : K.B 0 = 1 := by simp [B]

@[simp] theorem B_one : K.B 1 = 1 + K.b := by simp [B]

@[simp] theorem spinTerm_zero : K.spinTerm 0 = 0 := by simp [spinTerm]

@[simp] theorem spinTerm_one : K.spinTerm 1 = K.omegaH * K.B 1 := by
  rw [spinTerm, B_one, omegaH, d]
  have h := K.rPlus_pos.ne'
  field_simp
  linear_combination -K.a * K.rPlus_b

@[simp] theorem betac_zero : K.betac 0 = 0 := by simp [betac]

@[simp] theorem betac_one : K.betac 1 = K.b / (1 + K.b) := by simp [betac]

theorem A_pos {x : ℝ} (hx : x ∈ interior) : 0 < K.A x := by
  have he := mul_le_of_le_one_left hx.1.le K.b_le_one
  exact mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (he.trans_lt hx.2))

theorem B_pos (x : ℝ) : 0 < K.B x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg K.b_pos.le (sq_nonneg _))

theorem Z_pos (x t : ℝ) : 0 < K.Z x t := by
  have he := mul_le_of_le_one_right (mul_nonneg K.b_pos.le (sq_nonneg x)) (s_le_one t)
  unfold Z B
  linarith

theorem betac_nonneg (x : ℝ) : 0 ≤ K.betac x :=
  div_nonneg (mul_nonneg K.b_pos.le (sq_nonneg _)) (K.B_pos x).le

theorem betac_lt_one (x : ℝ) : K.betac x < 1 :=
  (div_lt_one (K.B_pos x)).mpr (lt_add_of_pos_left _ zero_lt_one)

theorem Z_div (x t : ℝ) : K.Z x t / K.B x = 1 - K.betac x * s t := by
  rw [Z, sub_div, div_self (K.B_pos x).ne', betac, div_mul_eq_mul_div]

theorem scale_spin {x : ℝ} (hx : 0 < x) :
    K.a = K.radius x ^ 2 * K.spinTerm x := by
  unfold radius spinTerm
  have hr := K.rPlus_pos.ne'
  field_simp

theorem scale_sq {x : ℝ} (hx : 0 < x) :
    K.a^2 = K.radius x ^ 2 * (K.b * x^2) := by
  unfold radius b d
  have hr := K.rPlus_pos.ne'
  field_simp

theorem scale_R {x : ℝ} (hx : 0 < x) :
    K.R (K.radius x) = K.radius x ^ 2 * K.B x := by
  rw [R, K.scale_sq hx, B, mul_add, mul_one]

theorem scale_delta {x : ℝ} (hx : 0 < x) :
    K.delta (K.radius x) = K.radius x ^ 2 * K.A x := by
  rw [delta, K.scale_R hx, B, A]
  have he : K.radius x * x = K.rPlus := div_mul_cancel₀ _ hx.ne'
  have hg : K.radius x * x * (1 + K.b) = 2 := he.symm ▸ K.rPlus_b
  linear_combination K.radius x * hg

theorem scale_sigma {x : ℝ} (hx : 0 < x) (t : ℝ) :
    K.sigma (K.radius x) t = K.radius x ^ 2 * K.Z x t := by
  rw [sigma, K.scale_R hx, K.scale_sq hx, Z]
  ring

theorem scale_beta {x : ℝ} (hx : 0 < x) : K.beta (K.radius x) = K.betac x := by
  have hn : K.radius x ≠ 0 := (div_pos K.rPlus_pos hx).ne'
  rw [beta, K.scale_R hx, K.scale_sq hx, mul_div_mul_left _ _ (pow_ne_zero _ hn)]
  rfl

end Kerr.Spin

