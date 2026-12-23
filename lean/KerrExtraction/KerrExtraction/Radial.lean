import KerrExtraction.Cap

/-!
# Radial identities on a field line

The function a/R tends to zero at x = 0 and to Ω_H at x = 1. The
difference between the signed end relation and its interior version is
an explicit multiple of the regular chart component of the two-form.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

namespace Spin

variable (K : Spin)

def radialRate (x : ℝ) : ℝ := K.spinTerm x / K.B x

@[simp] theorem radialRate_zero : K.radialRate 0 = 0 := by simp [radialRate]

@[simp] theorem radialRate_one : K.radialRate 1 = K.omegaH := by
  rw [radialRate, spinTerm_one, mul_div_cancel_right₀ _ (K.B_pos 1).ne']

theorem rate_eq {x : ℝ} (hx : 0 < x) : K.radialRate x = K.a / K.R (K.radius x) := by
  have hn : K.radius x ≠ 0 := (div_pos K.rPlus_pos hx).ne'
  rw [radialRate, K.scale_spin hx, K.scale_R hx, mul_div_mul_left _ _ (pow_ne_zero _ hn)]

theorem spinTerm_eq (x : ℝ) :
    K.spinTerm x = K.omegaH * (1 + K.b) * x^2 := by
  have hr := K.spinTerm_one
  rw [spinTerm, one_pow, mul_one, B_one] at hr
  unfold spinTerm
  rw [hr]

theorem B_deriv (x : ℝ) : HasDerivAt K.B (2 * K.b * x) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).const_mul K.b).const_add 1 using 1
  norm_num
  ring

theorem radialRate_deriv (x : ℝ) :
    HasDerivAt K.radialRate (2 * K.omegaH * (1 + K.b) * x / (K.B x)^2) x := by
  have hs : HasDerivAt K.spinTerm (2 * K.omegaH * (1 + K.b) * x) x := by
    rw [show K.spinTerm = fun z => K.omegaH * (1 + K.b) * z^2 from funext K.spinTerm_eq]
    convert ((hasDerivAt_id' x).fun_pow 2).const_mul (K.omegaH * (1 + K.b)) using 1
    norm_num
    ring
  convert hs.fun_div (K.B_deriv x) (K.B_pos x).ne' using 1
  rw [spinTerm_eq, B]
  ring

theorem radialRate_deriv_zero : HasDerivAt K.radialRate 0 0 := by
  simpa only [mul_zero, zero_div] using K.radialRate_deriv 0

theorem radialRate_deriv_extreme (he : K.b = 1) :
    HasDerivAt K.radialRate K.omegaH 1 := by
  have ht := K.radialRate_deriv 1
  rw [B_one, he] at ht
  convert ht using 1
  ring

theorem b_eq_one_iff : K.b = 1 ↔ K.a = 1 := by
  constructor
  · intro hb
    have hd : K.d = 1 := by
      unfold b at hb
      nlinarith [K.d_pos]
    rw [K.spin_of_d, hd, hb]
    norm_num
  · intro ha
    norm_num [b, d, rPlus, e, ha]

end Spin

/-- All three functions have radial variable x and fixed label p. -/
def qLine (K : Spin) (Y : ℝ → Slice) (p x : ℝ) := (Y x).q (K.betac x) p

def vLine (Y : ℝ → Slice) (p x : ℝ) := (Y x).pt ((Y x).angle p)

def chartLine (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε p x : ℝ) :=
  (Y x).chartXT K L ε x ((Y x).angle p)

def defect (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε p x : ℝ) :=
  qLine K Y p x * L.H p + p * (ε * (K.radialRate x - L.Ω p))

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p z ε : ℝ}

theorem vLine_pos (hy : (Y x).Regular) (hp : p ∈ positiveLabels) : 0 < vLine Y p x :=
  hy.pt_pos _ (hy.angle_positive hp)

theorem defect_eq (K : Spin) (L : Loads) (ε : ℝ) (hx : x ∈ interior)
    (hy : (Y x).Regular) (hp : p ∈ positiveLabels) :
    defect K Y L ε p x =
      chartLine K Y L ε p x * (x^2 * K.A x) *
        (-p / (K.rPlus * K.B x * vLine Y p x)) := by
  let t := (Y x).angle p
  have ht := hy.angle_positive hp
  have hr := K.cleared hx ht ε ((Y x).pr t) ((Y x).pt t) (L.Ω p) (L.H p)
  have hs := (s_pos ht).ne'
  have hv := (hy.pt_pos _ ht).ne'
  have hb := (K.B_pos x).ne'
  have hk := K.rPlus_pos.ne'
  unfold defect qLine chartLine vLine Slice.chartXT Slice.F Spin.radialRate
  rw [Slice.q_of_pos _ _ hp, hy.slope_formula _ hp, ← K.Z_div,
    hy.label_angle (Ioc_subset_Icc_self hp)]
  have he : pull (K.jacobian ε x) (K.field (K.radius x) t
      ((Y x).pr t) ((Y x).pt t) (L.Ω p) (L.H p)) 1 2 * (x^2 * K.A x) =
      -K.rPlus * K.residue ε x t ((Y x).pt t) (L.Ω p) (L.H p) / s t := by
    rw [eq_div_iff hs, mul_assoc, hr]
  dsimp only [t] at he
  rw [he]
  unfold Spin.residue
  field_simp

theorem defect_outer (h : SignedBoundary K (endSlopes K Y) L) (hp : p ∈ positiveLabels) :
    defect K Y L (-1) p 0 = 0 := by
  rw [defect, Spin.radialRate_zero, zero_sub, neg_one_mul, neg_neg]
  exact (h.signed p hp).outgoing

theorem defect_inner (h : SignedBoundary K (endSlopes K Y) L) (hp : p ∈ positiveLabels) :
    defect K Y L 1 p 1 = 0 := by
  rw [defect, Spin.radialRate_one, one_mul]
  exact (h.signed p hp).future

end Kerr

