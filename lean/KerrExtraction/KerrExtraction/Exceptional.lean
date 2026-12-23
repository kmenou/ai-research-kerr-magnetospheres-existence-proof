import KerrExtraction.Dense

/-!
# The exceptional radial rotation law

The rate 1/(a sin² θ) is incompatible with an extracting line. For
classifying radial solutions, its stream equation reduces to a derivative
of the integration constant H² − P_t²/a².
-/

noncomputable section

open Set Filter Topology

namespace Kerr.Spin

variable (K : Spin) {r t : ℝ}

def exceptional (t : ℝ) := 1 / (K.a * s t)

theorem exceptional_deriv (ht : t ∈ positiveLabels) :
    HasDerivAt K.exceptional (-ds t / (K.a * s t ^ 2)) t := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  have hd := (hasDerivAt_const t (1:ℝ)).fun_div ((s_derivative t).const_mul K.a)
    (mul_ne_zero ha hs)
  convert hd using 1
  field_simp
  ring

theorem zero_slip (ht : t ∈ positiveLabels) : K.slip t (K.exceptional t) = 0 := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  unfold slip exceptional
  field_simp
  ring

theorem light_exceptional (hr : 0 < r) (ht : t ∈ positiveLabels) :
    K.light r t (K.exceptional t) = -K.sigma r t / (K.a^2 * s t) := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  rw [light_split _ hr, K.zero_slip ht, exceptional, sigma]
  field_simp
  ring

theorem orbit_exceptional (hr : 0 < r) (ht : t ∈ positiveLabels) :
    K.orbit r t (K.exceptional t) = K.R r / K.a := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  rw [orbit_split _ hr, K.zero_slip ht, exceptional, mul_zero, zero_div, sub_zero]
  field_simp

theorem lightT_exceptional (r : ℝ) (ht : t ∈ positiveLabels) :
    K.lightT r t (K.exceptional t) = -ds t * K.R r / (K.a^2 * s t^2) := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  rw [lightT, K.zero_slip ht, exceptional]
  simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div, add_zero]
  field_simp

theorem exceptional_residual (hr : 0 < r) (ht : t ∈ positiveLabels)
    {m v : ℝ} (hm : m * v = -ds t / (K.a * s t^2)) (w n : ℝ) :
    K.rayResidual r t v w (K.exceptional t) m n =
      K.sigma r t * (n - w / K.a^2) := by
  have hc : K.orbit r t (K.exceptional t) * m * (s t * v ^ 2) =
      s t * K.lightT r t (K.exceptional t) * v := by
    rw [orbit_exceptional _ hr ht, K.lightT_exceptional r ht]
    calc
      _ = K.R r / K.a * (s t * v) * (m*v) := by ring
      _ = _ := by
        rw [hm]
        have ha := K.pos.ne'
        have hs := (s_pos ht).ne'
        field_simp
  rw [rayResidual, hc, add_sub_cancel_right, K.light_exceptional hr ht]
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  field_simp
  ring

end Kerr.Spin
