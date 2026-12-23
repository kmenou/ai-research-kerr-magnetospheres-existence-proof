import KerrExtraction.Cap

/-!
# An explicit consistency test for the boundary hypotheses

The test data have P(0,t) = P(1,t) = t. An angular correction in the bulk
cancels the *second* horizon pole at b = 1. This construction is used to
test the boundary and stress theorems only. No stream equation is imposed.
-/

noncomputable section

open Set

namespace Kerr.Example

def k (x : ℝ) := x^2 * (1 - x)
def c (t : ℝ) := (2 - t) / (2 - s t)
def cT (t : ℝ) := (2 - 4*t + t^2) / (2 - s t)^2

def top (x t : ℝ) := 2 - t + (1 - x)
def bot (x t : ℝ) := t + (1 - x)
def logR (x t : ℝ) := Real.log (top x t / bot x t)

def h (x t : ℝ) := 2 * c t * logR x t
def hT (x t : ℝ) :=
  2 * (cT t * logR x t - c t * (1 / top x t + 1 / bot x t))

def den (x t : ℝ) := 1 + k x * h x t
def P (x t : ℝ) := t / den x t
def v (x t : ℝ) := (den x t - k x * t * hT x t) / (den x t)^2

/-- The radial derivative is computed with x = r₊/r. -/
def family (K : Spin) (x : ℝ) : Slice :=
  ⟨P x, fun t => -(x^2 / K.rPlus) * deriv (fun z => P z t) x, v x⟩

variable {x t : ℝ}

theorem k_nonneg (hx : x ∈ labels) : 0 ≤ k x :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2)

theorem cs_pos (t : ℝ) : 0 < 2 - s t := by linarith [s_le_one t]

theorem c_pos (ht : t ∈ labels) : 0 < c t :=
  div_pos (by linarith [ht.2]) (cs_pos _)

theorem cT_le (ht : 0 ≤ t) : cT t ≤ 1 / (2 - s t) := by
  have hc := cs_pos t
  unfold cT
  field_simp
  unfold s
  nlinarith

theorem top_pos (hx : x ∈ labels) (ht : t ∈ labels) : 0 < top x t := by
  unfold top
  linarith [hx.2, ht.2]

theorem bot_pos (hx : x ∈ interior) (ht : t ∈ labels) : 0 < bot x t :=
  add_pos_of_nonneg_of_pos ht.1 (sub_pos.mpr hx.2)

theorem bot_pos_at_end (hx : x ∈ labels) (ht : t ∈ positiveLabels) : 0 < bot x t :=
  add_pos_of_pos_of_nonneg ht.1 (sub_nonneg.mpr hx.2)

theorem log_nonneg (ht : t ∈ labels) (hb : 0 < bot x t) : 0 ≤ logR x t := by
  apply Real.log_nonneg
  apply (one_le_div hb).mpr
  unfold top bot
  linarith [ht.2]

theorem log_bound (ht : t ∈ labels) (hb : 0 < bot x t) :
    logR x t ≤ (2 - t) / bot x t := by
  have hf : top x t / bot x t ≥ 1 := by
    apply (one_le_div hb).mpr
    unfold top bot
    linarith [ht.2]
  apply (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf)).trans
  field_simp
  unfold top bot
  linarith [ht.1]

theorem den_pos (hx : x ∈ labels) (ht : t ∈ labels) (hb : 0 < bot x t) :
    0 < den x t := by
  have hh : 0 ≤ h x t := mul_nonneg (mul_pos zero_lt_two (c_pos ht)).le (log_nonneg ht hb)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (k_nonneg hx) hh)

theorem hT_nonpos (hx : x ∈ labels) (ht : t ∈ labels) (hb : 0 < bot x t) :
    hT x t ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos zero_le_two
  apply sub_nonpos.mpr
  calc
    cT t * logR x t ≤ (1 / (2 - s t)) * ((2-t) / bot x t) :=
      mul_le_mul (cT_le ht.1) (log_bound ht hb) (log_nonneg ht hb)
        (div_pos zero_lt_one (cs_pos _)).le
    _ = c t * (1 / bot x t) := by unfold c; ring
    _ ≤ c t * (1 / top x t + 1 / bot x t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (div_pos zero_lt_one (top_pos hx ht)).le) (c_pos ht).le

theorem c_deriv (t : ℝ) : HasDerivAt c (cT t) t := by
  have hi := hasDerivAt_id' t
  have hs := hi.fun_mul (hi.const_sub 2)
  convert (hi.const_sub 2).fun_div (hs.const_sub 2) (cs_pos t).ne' using 1
  unfold cT s
  ring

theorem log_deriv (hx : x ∈ labels) (ht : t ∈ labels) (hb : 0 < bot x t) :
    HasDerivAt (logR x) (-(1 / top x t + 1 / bot x t)) t := by
  have hn := top_pos hx ht
  have ha : HasDerivAt (top x) (-1) t :=
    ((hasDerivAt_id' t).const_sub 2).add_const _
  have hd : HasDerivAt (bot x) 1 t := (hasDerivAt_id' t).add_const _
  convert (ha.fun_div hd hb.ne').log (div_pos hn hb).ne' using 1
  field_simp
  ring

theorem h_deriv (hx : x ∈ labels) (ht : t ∈ labels) (hb : 0 < bot x t) :
    HasDerivAt (h x) (hT x t) t := by
  convert ((c_deriv t).const_mul 2).fun_mul (log_deriv hx ht hb) using 1
  unfold hT
  ring

theorem P_deriv (hx : x ∈ interior) (ht : t ∈ labels) :
    HasDerivAt (P x) (v x t) t := by
  have hx' := Ioo_subset_Icc_self hx
  have hb := bot_pos hx ht
  have hd : HasDerivAt (den x) (k x * hT x t) t :=
    ((h_deriv hx' ht hb).const_mul _).const_add _
  convert (hasDerivAt_id' t).fun_div hd (den_pos hx' ht hb).ne' using 1
  unfold v
  ring


theorem v_pos (hx : x ∈ interior) (ht : t ∈ labels) : 0 < v x t := by
  have hx' := Ioo_subset_Icc_self hx
  have hb := bot_pos hx ht
  have hd := den_pos hx' ht hb
  have he := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (k_nonneg hx') ht.1)
    (hT_nonpos hx' ht hb)
  exact div_pos (sub_pos.mpr (he.trans_lt hd)) (sq_pos_of_pos hd)

theorem v_continuous (hx : x ∈ interior) : ContinuousOn (v x) labels := by
  intro t ht
  have hx' := Ioo_subset_Icc_self hx
  have hb := bot_pos hx ht
  have hn := top_pos hx' ht
  have hc : ContinuousAt c t := (c_deriv _).continuousAt
  have hl := (log_deriv hx' ht hb).continuousAt
  have hct : ContinuousAt cT t := by
    have hc' := (cs_pos t).ne'
    have hc'' := pow_ne_zero 2 hc'
    unfold cT
    exact ContinuousAt.div (by fun_prop) (by unfold s; fun_prop) hc''
  have htop : ContinuousAt (top x) t := by unfold top; fun_prop
  have hbot : ContinuousAt (bot x) t := by unfold bot; fun_prop
  have hh : ContinuousAt (hT x) t := continuousAt_const.mul
    ((hct.mul hl).sub (hc.mul ((continuousAt_const.div htop hn.ne').add
      (continuousAt_const.div hbot hb.ne'))))
  have hd : ContinuousAt (den x) t :=
    continuousAt_const.add (continuousAt_const.mul (h_deriv hx' ht hb).continuousAt)
  exact ((hd.sub ((continuousAt_const.mul (continuousAt_id' t)).mul hh)).div (hd.pow 2)
    (pow_ne_zero _ (den_pos hx' ht hb).ne')).continuousWithinAt

@[simp] theorem P_axis (x : ℝ) : P x 0 = 0 := zero_div _

@[simp] theorem P_wall (x : ℝ) (hx : x ∈ labels) : P x 1 = 1 := by
  have he : top x 1 = bot x 1 := by unfold top bot; ring
  have hb := (bot_pos_at_end hx wall_label).ne'
  simp [P, den, h, logR, he, div_self hb]

@[simp] theorem P_zero (t : ℝ) : P 0 t = t := by simp [P, den, k]
@[simp] theorem P_one (t : ℝ) : P 1 t = t := by simp [P, den, k]
@[simp] theorem v_zero (t : ℝ) : v 0 t = 1 := by simp [v, den, k]
@[simp] theorem v_one (t : ℝ) : v 1 t = 1 := by simp [v, den, k]

theorem regular (K : Spin) (x : ℝ) (hx : x ∈ labels) : (family K x).Regular := by
  refine ⟨P_axis x, P_wall x hx, ?_, ?_, ?_⟩
  · intro t ht
    change HasDerivWithinAt (P x) (v x t) labels t
    rcases hx.1.eq_or_lt with he | h₀
    · simpa only [← he, show P 0 = fun z => z from funext P_zero, v_zero] using
        (hasDerivAt_id' t).hasDerivWithinAt (s := labels)
    rcases hx.2.eq_or_lt with he | h₁
    · simpa only [he, show P 1 = fun z => z from funext P_one, v_one] using
        (hasDerivAt_id' t).hasDerivWithinAt (s := labels)
    exact (P_deriv ⟨h₀, h₁⟩ ht).hasDerivWithinAt
  · change ContinuousOn (v x) labels
    rcases hx.1.eq_or_lt with he | h₀
    · rw [← he, show v 0 = fun _ => 1 from funext v_zero]
      exact continuousOn_const
    rcases hx.2.eq_or_lt with he | h₁
    · rw [he, show v 1 = fun _ => 1 from funext v_one]
      exact continuousOn_const
    exact v_continuous ⟨h₀, h₁⟩
  · intro t ht
    change 0 < v x t
    rcases hx.1.eq_or_lt with he | h₀
    · simp [← he]
    rcases hx.2.eq_or_lt with he | h₁
    · simp [he]
    exact v_pos ⟨h₀, h₁⟩ (Ioc_subset_Icc_self ht)

end Kerr.Example

