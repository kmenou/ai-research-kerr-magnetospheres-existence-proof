import KerrExtraction.FlowBand
import KerrExtraction.Quantile

/-!
# Bounds from angular end data

These bounds are independent of how fast the data vary with spin. The
upper estimate uses only the horizon square integral. The lower one uses
the outgoing moment and a pair of quantiles, or just two square integrals.
-/

noncomputable section

open Set

namespace Kerr

/-- The upper estimate on the sum of the two potential lengths. -/
def squareLength (K : Spin) (Y : ℝ → Slice) (δ : ℝ) :=
  -(polarPotential (K.betac 0) (δ^2 / squareMass (Y 0)) +
    polarPotential (K.betac 1) (δ^2 / squareMass (Y 1)))

/-- An estimate that is uniform under a common square-integral bound B. -/
def commonLength (B δ : ℝ) := -Real.log (δ^2 / (2*B))

def lowerE (B δ : ℝ) := (1-δ)^4 / (B * commonLength B δ ^ 2)

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {δ B : ℝ}

theorem length_upper {x : ℝ} (K : Spin) (hy : (Y x).Regular)
    (hd : δ ∈ positiveLabels) :
    polarPotential (K.betac x) (δ^2 / squareMass (Y x)) ≤ DLine K Y x δ := by
  have ht := hy.angle_positive hd
  have he := hy.angle_lower hd
  exact (polar_mono K x).monotoneOn
    ⟨div_pos (sq_pos_of_pos hd.1) hy.squareMass_pos, he.trans ht.2⟩ ht he

namespace EndFlow

variable (h : EndFlow K Y L)
include h

theorem square_length (hd : δ ∈ positiveLabels) : lengthD K Y δ ≤ squareLength K Y δ :=
  neg_le_neg (add_le_add (length_upper K h.outer hd) (length_upper K h.inner hd))

theorem common_length (hd : δ ∈ positiveLabels)
    (ho : squareMass (Y 0) ≤ B) (hi : squareMass (Y 1) ≤ B) :
    lengthD K Y δ ≤ commonLength B δ := by
  apply neg_le_neg
  unfold endSum DLine
  linarith only [polar_log_bound (K := K) h.outer hd ho,
    polar_log_bound (K := K) h.inner hd hi]

theorem power_lower (hd : δ ∈ interior) :
    (1-δ)^4 / (moment K Y 0 * lengthD K Y δ^2) ≤ E K L := by
  have hf := h.flow_lower hd
  have hsq := pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (h.length_pos hd).le) hf 2
  have hbound := div_le_div_of_nonneg_right hsq (moment_pos K h.outer).le
  rw [div_pow, ← pow_mul, show 2 * 2 = 4 from rfl, div_div,
    mul_comm (lengthD K Y δ ^ 2)] at hbound
  exact hbound.trans h.fixed_torque.2.2.1

theorem power_lower_of_bounds {M R : ℝ} (hd : δ ∈ interior)
    (hm : moment K Y 0 ≤ M) (hr : lengthD K Y δ ≤ R) :
    (1-δ)^4 / (M * R^2) ≤ E K L := by
  have hp := moment_pos K h.outer
  have hl := h.length_pos hd
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hp (sq_pos_of_pos hl))
    (mul_le_mul hm (pow_le_pow_left₀ hl.le hr 2) (sq_nonneg _) (hp.le.trans hm))).trans
      (h.power_lower hd)

theorem power_upper : E K L ≤ squareMass (Y 1) / 2 := by
  have hi := inner_moment_bound K h.inner
  have hm := mul_le_mul_of_nonneg_right K.b_le_one h.inner.squareMass_pos.le
  linarith [h.at_half_speed.2.1]

/-- Square-integral trace estimates for the C¹ monotone class. -/
theorem square_bounds (hd : δ ∈ interior) :
    0 < squareLength K Y δ ∧
    (1-δ)^4 / (squareMass (Y 0) * squareLength K Y δ ^ 2) ≤ E K L ∧
    E K L ≤ squareMass (Y 1) / 2 := by
  have hl := h.square_length (Ioo_subset_Ioc_self hd)
  exact ⟨(h.length_pos hd).trans_le hl, h.power_lower_of_bounds hd
    (outer_moment_bound K h.outer) hl, h.power_upper⟩

theorem uniform_bounds (hd : δ ∈ interior)
    (ho : squareMass (Y 0) ≤ B) (hi : squareMass (Y 1) ≤ B) :
    0 < lowerE B δ ∧ lowerE B δ ≤ E K L ∧ E K L ≤ B/2 := by
  have hl := h.common_length (Ioo_subset_Ioc_self hd) ho hi
  have hp := h.outer.squareMass_pos.trans_le ho
  have hr := (h.length_pos hd).trans_le hl
  exact ⟨div_pos (pow_pos (sub_pos.mpr hd.2) _) (mul_pos hp (sq_pos_of_pos hr)),
    h.power_lower_of_bounds hd ((outer_moment_bound K h.outer).trans ho) hl,
    h.power_upper.trans (by linarith)⟩

end EndFlow
end Kerr
