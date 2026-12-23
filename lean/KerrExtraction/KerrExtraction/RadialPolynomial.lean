import KerrExtraction.AngleCoeffs
import Mathlib.Algebra.Polynomial.Roots

/-!
# A polynomial obstruction to exact radial flux

After multiplication by Σ² the purely angular equation is a polynomial
in r. Its odd part is affine in Σ after division by 2rs. If the polynomial
vanishes at infinitely many exterior radii, both odd coefficients vanish.
The negative arguments below evaluate a polynomial identity only.
-/

noncomputable section

open Set Polynomial

namespace Kerr

def polyRay (a e s₀ α β U V r : ℝ) :=
  (α + β * (r^2 + a^2)) * (r^2 + e)^2 + 2*r*s₀ * ((r^2 + e)*U - V)

theorem polyRay_odd {a e s₀ α β U V : ℝ} (hs : 0 < s₀)
    (hi : Set.Infinite {r | polyRay a e s₀ α β U V r = 0}) :
    U = 0 ∧ V = 0 := by
  let f : ℝ[X] :=
    (C α + C β * (X^2 + C (a^2))) * (X^2 + C e)^2 +
    C 2 * X * C s₀ * ((X^2 + C e)*C U - C V)
  have he (r : ℝ) : f.eval r = polyRay a e s₀ α β U V r := by
    simp only [f, polyRay, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub]
  have hf : f = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    simp only [he, eval_zero]
    exact hi
  have hz (r : ℝ) : polyRay a e s₀ α β U V r = 0 := by rw [← he, hf, eval_zero]
  have hodd (r : ℝ) (hr : r ≠ 0) : (r^2 + e)*U - V = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:ℝ) ≠ 0 by norm_num) hr) hs.ne')
    have hp := hz r
    have hn := hz (-r)
    unfold polyRay at hp hn
    linear_combination hp - hn
  have h₁ := hodd 1 (by norm_num)
  have h₂ := hodd 2 (by norm_num)
  constructor
  · linarith
  · have hu : U = 0 := by linarith
    rw [hu,mul_zero] at h₁
    linarith

namespace Spin

variable (K : Spin)

/-- Residual when P_r = P_rr = 0. Here v = P_t, w = P_tt, m = Ω′ and n = H H′. -/
def rayResidual (r t v w Ω m n : ℝ) :=
  s t * K.light r t Ω * w + s t * K.lightT r t Ω * v -
    K.orbit r t Ω * m * (s t * v^2) + K.sigma r t * n

def even₀ (t w n : ℝ) := s t * w - K.a^2 * s t * n

def even₂ (t v w Ω m n : ℝ) :=
  -(s t)^2*Ω^2*w - s t*ds t*Ω^2*v - (s t)^2*Ω*m*v^2 + n

def odd₁ (t v w Ω m : ℝ) :=
  - K.slip t Ω ^ 2 * w + 2*K.a*Ω*K.slip t Ω*ds t*v + K.a*s t*K.slip t Ω*m*v^2

def odd₀ (t v Ω : ℝ) := K.a^2 * K.slip t Ω ^ 2 * ds t * v

theorem radial_polynomial {r : ℝ} (hr : 0 < r) (t v w Ω m n : ℝ) :
    K.sigma r t ^ 2 * K.rayResidual r t v w Ω m n =
      polyRay K.a (K.a^2 * (1-t)^2) (s t) (K.even₀ t w n) (even₂ t v w Ω m n)
        (K.odd₁ t v w Ω m) (K.odd₀ t v Ω) r := by
  have hn := (K.sigma_pos hr t).ne'
  rw [rayResidual, K.light_split hr, K.orbit_split hr, polyRay, ← K.sigma_eq,
    ← R, even₀, even₂, odd₁, odd₀, lightT]
  field_simp
  unfold sigma
  ring

/-- Any nonconstant radial ansatz in a regular angular sector would have to
rotate at the exceptional rate Ω = 1/(a sin² θ). -/
theorem radial_rate {t v w Ω m n : ℝ} (ht : t ∈ Kerr.interior) (hv : 0 < v)
    (hi : Set.Infinite {r | 0 < r ∧ K.rayResidual r t v w Ω m n = 0}) :
    Ω = 1 / (K.a * s t) := by
  have hs := s_pos (Ioo_subset_Ioc_self ht)
  have hb := polyRay_odd (a := K.a) (e := K.a^2 * (1-t)^2)
    (α := K.even₀ t w n) (β := even₂ t v w Ω m n)
    (U := K.odd₁ t v w Ω m) (V := K.odd₀ t v Ω) hs (hi.mono (by
      intro r hr
      rw [mem_setOf_eq, ← K.radial_polynomial hr.1, hr.2, mul_zero]))
  have hd : 0 < ds t := mul_pos zero_lt_two (sub_pos.mpr ht.2)
  have hc : K.slip t Ω = 0 := by
    by_contra hn
    have ha := K.pos
    exact (show 0 < K.odd₀ t v Ω by unfold odd₀; positivity).ne' hb.2
  rw [slip] at hc
  apply (eq_div_iff (mul_pos K.pos hs).ne').mpr
  linarith

end Spin
end Kerr
