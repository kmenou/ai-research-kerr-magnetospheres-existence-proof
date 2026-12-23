import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin and coordinate factors

In mass-one units we use positive spin up to and including the extremal value.
The exterior is open at the horizon even when the two roots coincide.
The coordinate named `t` is the polar coordinate 1 − cos θ. Time is T.
-/

noncomputable section

namespace Kerr

/-- Positive dimensionless Kerr spin. -/
structure Spin where
  a : ℝ
  pos : 0 < a
  le_one : a ≤ 1

/-- The factor sin² θ in the polar coordinate t = 1 − cos θ. -/
def s (t : ℝ) : ℝ := t * (2 - t)

theorem s_eq (t : ℝ) : s t = 1 - (1 - t) ^ 2 := by unfold s; ring

theorem s_pos {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < s t :=
  mul_pos ht.1 (by linarith [ht.2])

theorem s_le_one (t : ℝ) : s t ≤ 1 := by
  rw [s_eq]
  exact sub_le_self _ (sq_nonneg _)

namespace Spin

variable (K : Spin)

def e : ℝ := Real.sqrt (1 - K.a ^ 2)
def rPlus : ℝ := 1 + K.e
def rMinus : ℝ := 1 - K.e
def d : ℝ := K.a / K.rPlus
def b : ℝ := K.d ^ 2
def omegaH : ℝ := K.d / 2
def R (r : ℝ) : ℝ := r ^ 2 + K.a ^ 2
def delta (r : ℝ) : ℝ := K.R r - 2 * r
def sigma (r t : ℝ) : ℝ := K.R r - K.a ^ 2 * s t
def beta (r : ℝ) : ℝ := K.a ^ 2 / K.R r

theorem e_nonneg : 0 ≤ K.e := Real.sqrt_nonneg _

theorem e_sq : K.e ^ 2 = 1 - K.a ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [K.pos, K.le_one]

theorem one_le_rPlus : 1 ≤ K.rPlus := le_add_of_nonneg_right K.e_nonneg

theorem rPlus_pos : 0 < K.rPlus := lt_of_lt_of_le zero_lt_one K.one_le_rPlus

theorem d_pos : 0 < K.d := div_pos K.pos K.rPlus_pos

theorem d_le_one : K.d ≤ 1 :=
  (div_le_one K.rPlus_pos).mpr (K.le_one.trans K.one_le_rPlus)

theorem b_pos : 0 < K.b := sq_pos_of_pos K.d_pos

theorem b_le_one : K.b ≤ 1 := by
  unfold b
  nlinarith [K.d_pos, K.d_le_one]

theorem omegaH_pos : 0 < K.omegaH := half_pos K.d_pos

theorem R_pos (r : ℝ) : 0 < K.R r :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos K.pos)

theorem sigma_eq (r t : ℝ) : K.sigma r t = r ^ 2 + K.a ^ 2 * (1 - t) ^ 2 := by
  unfold sigma R
  rw [s_eq]
  ring

theorem sigma_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < K.sigma r t := by
  rw [sigma_eq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem delta_factor (r : ℝ) :
    K.delta r = (r - K.rPlus) * (r - K.rMinus) := by
  unfold delta R rPlus rMinus
  nlinarith [K.e_sq]

theorem delta_pos {r : ℝ} (hr : K.rPlus < r) : 0 < K.delta r := by
  rw [delta_factor]
  have h : K.rMinus ≤ K.rPlus := by
    unfold rMinus rPlus
    linarith [K.e_nonneg]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr (h.trans_lt hr))

theorem R_horizon : K.R K.rPlus = 2 * K.rPlus := by
  have h := K.delta_factor K.rPlus
  rw [sub_self, zero_mul] at h
  exact sub_eq_zero.mp h

theorem omegaH_eq : K.omegaH = K.a / K.R K.rPlus := by
  rw [R_horizon]
  unfold omegaH d
  rw [div_div]
  ring

theorem rPlus_b : K.rPlus * (1 + K.b) = 2 := by
  have h := K.R_horizon
  unfold R at h
  unfold b d
  have hn := K.rPlus_pos.ne'
  field_simp
  nlinarith

theorem spin_of_d : K.a = 2 * K.d / (1 + K.b) := by
  have h : 0 < 1 + K.b := add_pos zero_lt_one K.b_pos
  apply (eq_div_iff h.ne').mpr
  calc
    K.a * (1 + K.b) = K.d * (K.rPlus * (1 + K.b)) := by
      rw [← mul_assoc, d, div_mul_cancel₀ _ K.rPlus_pos.ne']
    _ = _ := by rw [rPlus_b, mul_comm]

end Spin

end Kerr
