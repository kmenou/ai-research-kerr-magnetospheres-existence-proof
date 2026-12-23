import KerrExtraction.Weight

/-!
# Flux quantiles from a square-integral bound

The identities below use Lebesgue measure in t = 1 − cos θ. The Cauchy
inequality is obtained by integration of an elementary nonnegative square.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

namespace Slice.Regular

variable {A : Slice} {p t : ℝ} (h : A.Regular)
include h

theorem pt_integral (ht : t ∈ labels) :
    (∫ y in (0:ℝ)..t, A.pt y) = A.P t := by
  have he := h.substitute (continuousOn_const (c := (1:ℝ))) zero_label ht
  simpa [h.axis] using he

theorem square_integral (ht : t ∈ labels) (c : ℝ) :
    2*c * A.P t ≤ squareMass A + t * c^2 := by
  have hd := on_interval h.continuous_pt zero_label ht
  have hi := on_interval (h.continuous_pt.pow 2) zero_label ht
  have hc : IntervalIntegrable (fun _ : ℝ => c^2) volume 0 t := intervalIntegrable_const
  have he : (∫ y in (0:ℝ)..t, 2*c * A.pt y) ≤
      ∫ y in (0:ℝ)..t, (A.pt y)^2 + c^2 := by
    apply intervalIntegral.integral_mono_on ht.1 (hd.const_mul _) (hi.add hc)
    intro y _
    nlinarith [sq_nonneg (A.pt y - c)]
  rw [intervalIntegral.integral_const_mul, h.pt_integral ht, intervalIntegral.integral_add hi hc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  have hh := total.band_nonneg (h.continuous_pt.pow 2) (fun _ _ => sq_nonneg _)
    ht wall_mem ht.2
  rw [← cumulative_sub (h.continuous_pt.pow 2) ht wall_mem] at hh
  exact he.trans (add_le_add_right (sub_nonneg.mp hh) _)

theorem one_le_squareMass : 1 ≤ squareMass A := by
  have ht := h.square_integral wall_mem 1
  rw [h.wall] at ht
  linarith

theorem squareMass_pos : 0 < squareMass A :=
  zero_lt_one.trans_le h.one_le_squareMass

theorem flux_square_le (ht : t ∈ positiveLabels) :
    A.P t ^ 2 ≤ squareMass A * t := by
  have hi := h.square_integral (Ioc_subset_Icc_self ht) (A.P t / t)
  have ht0 := ht.1
  field_simp at hi
  linarith

theorem angle_lower (hp : p ∈ positiveLabels) :
    p^2 / squareMass A ≤ A.angle p := by
  have hi := h.flux_square_le (h.angle_positive hp)
  rw [h.label_angle (Ioc_subset_Icc_self hp), mul_comm] at hi
  exact (div_le_iff₀ h.squareMass_pos).mpr hi

theorem angle_bound (hp : p ∈ positiveLabels) {B : ℝ} (hb : squareMass A ≤ B) :
    p^2 / B ≤ A.angle p :=
  (div_le_div_of_nonneg_left (sq_nonneg _) h.squareMass_pos hb).trans (h.angle_lower hp)

theorem squareMass_le {M : ℝ} (hu : ∀ t ∈ positiveLabels, A.pt t ≤ M) :
    squareMass A ≤ M := by
  have he := total.mono (h.continuous_pt.pow 2) (continuousOn_const (c := M) |>.mul
    h.continuous_pt) (fun t ht => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hu _ ht) (h.pt_pos t ht).le)
  rw [total.scale, show total A.pt = 1 from (h.pt_integral wall_mem).trans h.wall,
    mul_one] at he
  exact he

end Slice.Regular

theorem polar_mono (K : Spin) (x : ℝ) : StrictMonoOn (polarPotential (K.betac x))
    positiveLabels := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ ht => (polar_deriv _ ht).continuousAt.continuousWithinAt)
  intro t ht
  have hmem : t ∈ positiveLabels := interior_subset ht
  rw [(polar_deriv _ hmem).deriv, sub_pos]
  exact (lt_div_iff₀ (s_pos hmem)).mpr (sub_pos.mp (factor_denom K x t))

theorem polar_log_bound {K : Spin} {Y : ℝ → Slice} {x p B : ℝ} (hy : (Y x).Regular)
    (hp : p ∈ positiveLabels) (hb : squareMass (Y x) ≤ B) :
    1 / 2 * Real.log (p^2 / (2*B)) ≤ (Y x).D (K.betac x) p := by
  have ht := hy.angle_positive hp
  have hB := hy.squareMass_pos.trans_le hb
  have hr : 0 < 2 - (Y x).angle p := by linarith [ht.2]
  have hlo : p^2 / (2*B) ≤ (Y x).angle p / (2 - (Y x).angle p) := by
    rw [mul_comm (2:ℝ), ← div_div]
    exact div_le_div₀ ht.1.le (hy.angle_bound hp hb) hr (by linarith [ht.1])
  have hlog := Real.log_le_log (div_pos (sq_pos_of_pos hp.1) (by positivity)) hlo
  exact (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (le_add_of_nonneg_right (mul_nonneg (K.betac_nonneg x) (sub_nonneg.mpr ht.2)))

end Kerr
