import KerrExtraction.ExampleShape
import KerrExtraction.Radial

/-!
# Factoring both chart numerators for the example

The two pointwise traces are the identity in the variable t. We keep the
radial factors explicit in order to check boundedness at the double root.
-/

noncomputable section

open Set

namespace Kerr.Example

def w (K : Spin) (p : ℝ) := K.omegaH * (1 + K.b) / (2 + 2*K.b - K.b*s p)

def loads (K : Spin) : Loads := ⟨w K, fun p => -w K p * s p⟩

def G (x t : ℝ) := -t * h x t / den x t
def W (x t : ℝ) := -(h x t * den x t + t * hT x t) / (den x t)^2
def U (x t : ℝ) := (2 - 2*t) * G x t - k x * (G x t)^2

def C (K : Spin) (x t : ℝ) := x^2 * (2 + K.b - K.b*s t) - 1
def M (K : Spin) (x t : ℝ) :=
  C K x t * s t * W x t - (K.Z x t + K.b*x^2*s t*v x t) * U x t
def N (K : Spin) (x t : ℝ) :=
  -(2 + 2*K.b*(1 - s t)) * s t +
    (1 - x) * (-C K x t * s t * W x t + (K.b*x^2*s t*v x t - K.Z x t) * U x t)
def J (K : Spin) (x t : ℝ) := -2*(x+1)*s t + x^2 * M K x t

variable (K : Spin) {x t : ℝ}

theorem w_den_pos (p : ℝ) : 0 < 2 + 2*K.b - K.b*s p := by
  linarith [mul_le_of_le_one_right K.b_pos.le (s_le_one p), K.b_pos]

theorem w_pos (p : ℝ) : 0 < w K p :=
  div_pos (mul_pos K.omegaH_pos (add_pos zero_lt_one K.b_pos)) (w_den_pos K p)

theorem w_continuous : Continuous (w K) := by
  unfold w
  exact Continuous.div continuous_const (by unfold s; fun_prop)
    (fun p => (w_den_pos K p).ne')

theorem loads_continuous : (loads K).ContinuousLoads :=
  ⟨(w_continuous K).continuousOn,
    ((w_continuous K).neg.mul (show Continuous s by unfold s; fun_prop)).continuousOn⟩

theorem scale_w (x p : ℝ) :
    K.spinTerm x - w K p * K.B x = w K p * C K x p := by
  have hw : w K p * (2 + 2*K.b - K.b*s p) = K.omegaH * (1 + K.b) :=
    div_mul_cancel₀ _ (w_den_pos K p).ne'
  rw [Spin.spinTerm_eq, Spin.B, C]
  linear_combination -x^2 * hw

theorem P_expand (hd : den x t ≠ 0) : P x t = t + k x * G x t := by
  unfold P G
  field_simp
  unfold den
  ring

theorem v_expand (hd : den x t ≠ 0) : v x t = 1 + k x * W x t := by
  unfold v W
  field_simp
  unfold den
  ring

theorem s_expand (hd : den x t ≠ 0) : s (P x t) = s t + k x * U x t := by
  rw [P_expand hd]
  unfold s U
  ring

theorem C_expand (hd : den x t ≠ 0) : C K x (P x t) =
    C K x t - K.b*x^2*k x*U x t := by
  unfold C
  rw [s_expand hd]
  ring

theorem future_factor (hd : den x t ≠ 0) :
    K.residue 1 x t (v x t) ((loads K).Ω (P x t)) ((loads K).H (P x t)) =
      w K (P x t) * (1 - x) * J K x t := by
  simp only [Spin.residue, loads, scale_w, C_expand K hd, s_expand hd, v_expand hd]
  unfold J M
  rw [v_expand hd]
  unfold C Spin.Z Spin.B k
  ring

theorem outgoing_factor (hd : den x t ≠ 0) :
    K.residue (-1) x t (v x t) ((loads K).Ω (P x t)) ((loads K).H (P x t)) =
      w K (P x t) * x^2 * N K x t := by
  simp only [Spin.residue, loads, scale_w, C_expand K hd, s_expand hd, v_expand hd]
  unfold N
  rw [v_expand hd]
  unfold C Spin.Z Spin.B k
  ring

/-- The nontrivial cancellation at the double horizon. -/
theorem double_root (he : K.b = 1) (ht : t ∈ positiveLabels) : J K 1 t = 0 := by
  have hc := (cs_pos t).ne'
  have hb := ht.1.ne'
  have ha : 0 < 2 - t := by linarith [ht.2]
  simp only [J, M, U, W, G, den, k, C, Spin.Z, Spin.B, he, v_one, h, hT, c, cT,
    top, bot, sub_self, add_zero, mul_zero, zero_mul, one_pow, div_one, mul_one, one_mul]
  field_simp
  unfold s
  ring

end Kerr.Example

