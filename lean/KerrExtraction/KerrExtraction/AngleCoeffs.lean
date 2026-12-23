import KerrExtraction.Critical

/-!
# Fixed-rotation angular coefficients

These forms separate the polynomial and odd-in-r parts of the stream
numerator. They will be used only at exterior radii and positive angles.
-/

noncomputable section

open Set

namespace Kerr

def ds (t : ℝ) := 2 * (1-t)

theorem s_derivative (t : ℝ) : HasDerivAt s (ds t) t := by
  convert (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 2) using 1
  unfold ds
  ring

namespace Spin

variable (K : Spin) {r : ℝ}

def slip (t Ω : ℝ) := 1 - K.a * Ω * s t

theorem light_split (hr : 0 < r) (t Ω : ℝ) :
    K.light r t Ω = 1 - s t * K.R r * Ω^2 -
      2*r * K.slip t Ω ^ 2 / K.sigma r t := by
  have hn := (K.sigma_pos hr t).ne'
  unfold light gTT gTφ gφφ slip
  field_simp
  ring

theorem orbit_split (hr : 0 < r) (t Ω : ℝ) :
    K.orbit r t Ω = s t * K.R r * Ω -
      2*r * K.a * s t * K.slip t Ω / K.sigma r t := by
  have hn := (K.sigma_pos hr t).ne'
  unfold orbit gTφ gφφ slip
  field_simp
  ring

def lightT (r t Ω : ℝ) :=
  -(ds t) * K.R r * Ω^2 +
    2*r * (2 * K.a * Ω * K.slip t Ω * ds t * K.sigma r t -
      K.a^2 * K.slip t Ω ^ 2 * ds t) / K.sigma r t ^ 2

theorem light_angle (hr : 0 < r) (t Ω : ℝ) :
    HasDerivAt (fun y => K.light r y Ω) (K.lightT r t Ω) t := by
  have ht := s_derivative t
  have hs : HasDerivAt (K.sigma r) (-(K.a^2 * ds t)) t :=
    (ht.const_mul (K.a^2)).const_sub _
  have hc : HasDerivAt (fun y => K.slip y Ω) (-(K.a * Ω * ds t)) t :=
    (ht.const_mul (K.a * Ω)).const_sub _
  have hr' := (((ht.mul_const (K.R r)).mul_const (Ω^2)).const_sub 1).fun_sub
    (((hc.fun_pow 2).const_mul (2*r)).fun_div hs (K.sigma_pos hr t).ne')
  simp_rw [K.light_split hr]
  convert hr' using 1
  unfold lightT
  ring

theorem dt_frozen {z : Point} (hz : z ∈ openBox) (Ω : ℝ) :
    dt (frozen K Ω) z = K.lightT (K.radius z.1) z.2 Ω :=
  (EM.dt_deriv (x := z.1) (t := z.2) (EM.frozen_diff K hz Ω)).unique
    (K.light_angle (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2 Ω)

theorem slip_pos {Ω : ℝ} (t : ℝ) (hΩ : 0 < Ω) (hh : Ω < K.omegaH) :
    0 < K.slip t Ω := by
  have he := mul_le_of_le_one_right (mul_pos K.pos hΩ).le (s_le_one t)
  have hω : Ω < 1 := by unfold omegaH at hh; linarith [K.d_le_one]
  exact sub_pos.mpr (he.trans_lt ((mul_le_of_le_one_left hΩ.le K.le_one).trans_lt hω))

end Spin
end Kerr
