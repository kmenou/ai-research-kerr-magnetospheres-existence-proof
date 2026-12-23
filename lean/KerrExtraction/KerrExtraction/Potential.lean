import KerrExtraction.Corner

/-!
# An integrated form of the end law

At fixed radius consider D minus its end value and the predicted multiple
of D₀+D₁. For its angular derivative the factor p_t cancels. This gives
uniform estimates on compact bands without any bound on the inverse slope.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε t : ℝ}

def DLine (K : Spin) (Y : ℝ → Slice) (x p : ℝ) := (Y x).D (K.betac x) p

def endSum (K : Spin) (Y : ℝ → Slice) (p : ℝ) := DLine K Y 0 p + DLine K Y 1 p

def shiftFactor (K : Spin) (ε z x : ℝ) :=
  ε * (K.radialRate x - K.radialRate z) / K.omegaH

def remainderD (K : Spin) (Y : ℝ → Slice) (ε z x p : ℝ) :=
  DLine K Y x p - DLine K Y z p - shiftFactor K ε z x * endSum K Y p

theorem remainderD_base (K : Spin) (Y : ℝ → Slice) (ε z p : ℝ) :
    remainderD K Y ε z z p = 0 := by simp [remainderD, shiftFactor]

theorem DLine_wall (K : Spin) (hy : (Y x).Regular) : DLine K Y x 1 = 0 := by
  simpa only [Slice.logPotential, Function.comp_apply, Real.exp_zero, DLine] using
    hy.log_wall (K.betac x)

theorem remainderD_wall (K : Spin) (hy : ∀ u ∈ labels, (Y u).Regular)
    (ε : ℝ) (hz : z ∈ labels) (hx : x ∈ labels) : remainderD K Y ε z x 1 = 0 := by
  simp only [remainderD, endSum, DLine_wall K (hy x hx), DLine_wall K (hy z hz),
    DLine_wall K (hy 0 zero_label), DLine_wall K (hy 1 wall_mem), sub_zero, add_zero, mul_zero]

theorem DLine_angular (K : Spin) (hy : (Y x).Regular) (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (DLine K Y x) (qLine K Y p x / p) labels p := by
  unfold DLine qLine
  rw [Slice.q_of_pos _ _ hp, Slice.slopeAt, mul_div_cancel_left₀ _ hp.1.ne',
    (hy.D_deriv _ hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p (Ioc_subset_Icc_self hp))]
  exact hy.D_deriv _ hp

theorem remainderD_angular (K : Spin) (hy : ∀ u ∈ labels, (Y u).Regular)
    (ε : ℝ) (hz : z ∈ labels) (hx : x ∈ labels) (hp : p ∈ positiveLabels) :
    HasDerivWithinAt (remainderD K Y ε z x)
      (qLine K Y p x / p - qLine K Y p z / p -
        shiftFactor K ε z x * (qLine K Y p 0 / p + qLine K Y p 1 / p)) labels p :=
  ((DLine_angular K (hy x hx) hp).sub (DLine_angular K (hy z hz) hp)).sub
    (((DLine_angular K (hy 0 zero_label) hp).add (DLine_angular K (hy 1 wall_mem) hp)).const_mul _)

theorem remainderD_coeff (hb : SignedBoundary K (endSlopes K Y) L)
    (hp : p ∈ positiveLabels) (hzero : defect K Y L ε p z = 0) (x : ℝ) :
    qLine K Y p x / p - qLine K Y p z / p -
      shiftFactor K ε z x * (qLine K Y p 0 / p + qLine K Y p 1 / p) =
    defect K Y L ε p x / (p * L.H p) := by
  have hn := (hb.current_neg hp).ne
  have hk := K.omegaH_pos.ne'
  have hp0 := hp.1.ne'
  have hq : (qLine K Y p 0 + qLine K Y p 1) * L.H p = -p * K.omegaH :=
    (hb.signed p hp).balance
  rw [← add_div, ← sub_div, ← mul_div_assoc, ← sub_div]
  unfold defect at hzero ⊢
  unfold shiftFactor
  field_simp
  linear_combination -K.omegaH * hzero - ε * (K.radialRate x - K.radialRate z) * hq

/-- The derivative with respect to polar angle coordinate t. -/
theorem remainderD_derivative (hy : ∀ u ∈ labels, (Y u).Regular)
    (hb : SignedBoundary K (endSlopes K Y) L) (hz : z ∈ labels)
    (hz' : ∀ p ∈ positiveLabels, defect K Y L ε p z = 0)
    (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    HasDerivWithinAt (fun y => remainderD K Y ε z x ((Y x).P y))
      (x^2 * K.A x * (-(Y x).chartXT K L ε x t /
        (K.rPlus * K.B x * L.H ((Y x).P t)))) labels t := by
  have hx' := Ioo_subset_Icc_self hx
  have ht' := Ioc_subset_Icc_self ht
  have hm := hy x hx'
  have hp := hm.positive ht
  have hd := remainderD_angular K hy ε hz hx' hp
  rw [remainderD_coeff hb hp (hz' _ hp), defect_eq K L ε hx hm hp] at hd
  have hr := hd.comp t (hm.angular t ht') hm.maps
  rw [chartLine, vLine, hm.angle_label ht'] at hr
  have hn := hp.1.ne'
  have hv := (hm.pt_pos _ ht).ne'
  have hH := (hb.current_neg hp).ne
  have hB := (K.B_pos x).ne'
  have hR := K.rPlus_pos.ne'
  convert hr using 1
  field_simp

end Kerr

