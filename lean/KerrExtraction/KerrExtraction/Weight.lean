import KerrExtraction.Total
import KerrExtraction.Ends

/-!
# The two angular distributions and their moments

At either end let t(p) be the inverse angular map. The weight in flux
coordinates A = s(t) P_t(t) / (1 − β s(t)) equals p/q for p > 0.
It is continuous even if the polar derivative vanishes.
-/

noncomputable section

open Set MeasureTheory

namespace Kerr

/-- Angular factor multiplying the angular flux density. -/
def factor (K : Spin) (x t : ℝ) := s t / (1 - K.betac x * s t)

/-- A in the fixed-flux estimates, written in label space. -/
def weight (K : Spin) (Y : ℝ → Slice) (x p : ℝ) :=
  factor K x ((Y x).angle p) * (Y x).pt ((Y x).angle p)

/-- M in the estimates. Only x=0 and x=1 are used in the bounds. -/
def moment (K : Spin) (Y : ℝ → Slice) (x : ℝ) := total (weight K Y x)

/-- Unweighted square integral of the angular flux density in angle space. -/
def squareMass (A : Slice) := total (fun t => A.pt t ^ 2)

variable {K : Spin} {Y : ℝ → Slice} {x t p : ℝ}

theorem factor_denom (K : Spin) (x t : ℝ) : 0 < 1 - K.betac x * s t :=
  sub_pos.mpr ((mul_le_of_le_one_right (K.betac_nonneg x) (s_le_one t)).trans_lt
    (K.betac_lt_one x))

theorem factor_continuous (K : Spin) (x : ℝ) : Continuous (factor K x) := by
  have hs : Continuous s := continuous_id.mul (continuous_const.sub continuous_id)
  exact hs.div (continuous_const.sub (continuous_const.mul hs))
    (fun t => (factor_denom K x t).ne')

theorem factor_pos (K : Spin) (x : ℝ) (ht : t ∈ positiveLabels) : 0 < factor K x t :=
  div_pos (s_pos ht) (factor_denom K x t)

theorem factor_le (K : Spin) (x t : ℝ) : factor K x t ≤ 1 / (1 - K.betac x) := by
  rw [factor, div_le_div_iff₀ (factor_denom K x t) (sub_pos.mpr (K.betac_lt_one x))]
  linarith [s_le_one t]

theorem weight_pos (K : Spin) (hy : (Y x).Regular) (hp : p ∈ positiveLabels) :
    0 < weight K Y x p :=
  mul_pos (factor_pos K x (hy.angle_positive hp)) (hy.pt_pos _ (hy.angle_positive hp))

theorem weight_axis (K : Spin) (hy : (Y x).Regular) : weight K Y x 0 = 0 := by
  simp [weight, hy.angle_axis, factor, s]

theorem weight_continuous (K : Spin) (hy : (Y x).Regular) :
    ContinuousOn (weight K Y x) labels :=
  ((factor_continuous K x).comp_continuousOn hy.angle_continuous).mul
    (hy.continuous_pt.comp hy.angle_continuous (fun _ hp => hy.angle_mem hp))

theorem weight_q (K : Spin) (hy : (Y x).Regular) (hp : p ∈ positiveLabels) :
    weight K Y x p * (Y x).q (K.betac x) p = p := by
  rw [Slice.q_of_pos _ _ hp, hy.slope_formula _ hp, weight, factor]
  have hd := (factor_denom K x ((Y x).angle p)).ne'
  have hs := (s_pos (hy.angle_positive hp)).ne'
  have hpt := (hy.pt_pos _ (hy.angle_positive hp)).ne'
  field_simp
  rw [mul_comm (s _) (K.betac x), mul_div_cancel_left₀ _ hd]

theorem moment_pos (K : Spin) (hy : (Y x).Regular) : 0 < moment K Y x :=
  total.pos (weight_continuous K hy) (fun _ hp => weight_pos K hy hp)

theorem moment_angular (K : Spin) (hy : (Y x).Regular) :
    moment K Y x = total (fun t => factor K x t * (Y x).pt t ^ 2) := by
  have h := hy.substitute (weight_continuous K hy) zero_label wall_mem
  rw [hy.axis, hy.wall] at h
  unfold moment total
  rw [← h]
  apply integral_congr_Ioc zero_le_one
  intro t ht
  rw [weight, hy.angle_label (Ioc_subset_Icc_self ht), sq, mul_assoc]

theorem moment_bound (K : Spin) (hy : (Y x).Regular) :
    moment K Y x ≤ 1 / (1 - K.betac x) * squareMass (Y x) := by
  rw [moment_angular K hy, squareMass, ← total.scale]
  have hc := hy.continuous_pt.pow 2
  exact total.mono ((factor_continuous K x).continuousOn.mul hc) (continuousOn_const.mul hc)
    (fun t _ => mul_le_mul_of_nonneg_right (factor_le K x t) (sq_nonneg _))

theorem outer_moment_bound (K : Spin) (ho : (Y 0).Regular) :
    moment K Y 0 ≤ squareMass (Y 0) := by
  simpa using moment_bound K ho

theorem inner_moment_bound (K : Spin) (hi : (Y 1).Regular) :
    moment K Y 1 ≤ (1 + K.b) * squareMass (Y 1) := by
  have hb := K.b_pos
  have he : 1 / (1 - K.betac 1) = 1 + K.b := by
    rw [Spin.betac_one, one_sub_div (by positivity : (1:ℝ) + K.b ≠ 0),
      add_sub_cancel_right, div_div_eq_mul_div]
    ring
  rw [← he]
  exact moment_bound K hi

end Kerr
