import KerrExtraction.ConeBulk
import KerrExtraction.Total

/-!
# Exact energy test for the two null witnesses

Although the load Ω is unbounded at the pole, the stress integral is
finite. Its sign reverses between the two branches.
-/

noncomputable section

open Set MeasureTheory Kerr.EM

namespace Kerr.Cone.Example

def shape (t : ℝ) := t / (2-t)
def primitive (t : ℝ) := -2 * Real.log (2-t) - t

theorem shape_pos {t : ℝ} (ht : t ∈ positiveLabels) : 0 < shape t :=
  div_pos ht.1 (by linarith [ht.2])

theorem shape_continuous : ContinuousOn shape labels :=
  continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun t ht => (show 0 < 2-t by linarith [ht.2]).ne')

theorem primitive_deriv {t : ℝ} (ht : t ∈ labels) :
    HasDerivAt primitive (shape t) t := by
  have hn : 0 < 2-t := by linarith [ht.2]
  have hd := (((hasDerivAt_id' t).const_sub 2).log hn.ne').const_mul (-2:ℝ)
  convert hd.fun_sub (hasDerivAt_id' t) using 1
  unfold shape
  field_simp
  ring

theorem shape_integral : total shape = 2 * Real.log 2 - 1 := by
  have hc : ContinuousOn primitive labels := fun _ ht =>
    (primitive_deriv ht).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun _ hu => primitive_deriv (Ioo_subset_Icc_self hu))
    (on_interval shape_continuous zero_label wall_mem)
  unfold total
  rw [he, primitive, primitive]
  norm_num
  ring

theorem log_two_bound : 0 < 2 * Real.log 2 - 1 := by
  rw [← shape_integral]
  exact total.pos shape_continuous (fun _ ht => shape_pos ht)

variable {K : Spin} {ε x t : ℝ}

theorem ring_eq (K : Spin) (ε : ℝ) (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    EM.ring K (radialField K ε) x t = (-8 * Real.pi * ε / K.a^2) * shape t := by
  have hh : EM.ring K (radialField K ε) x t =
      profile.energyRing K (load K ε 0) (K.radius x) t := by
    rw [EM.ring, radial_eq K ε x ht, as_loads K ε 0 x (Ioc_subset_Icc_self ht)]
    rfl
  have ha := K.pos.ne'
  have hs := ht.1.ne'
  have ht' := Ioc_subset_Icc_self ht
  have h₂ : 0 < 2-t := by linarith [ht.2]
  rw [hh, Slice.energyRing_eq _ _ (K.radius_ext hx) ht]
  change -2 * Real.pi * omega K (t^2) * J K ε 0 t * (2*t) = _
  rw [omega_at K ht', null_J _ _ ht', Spin.exceptional, shape, s]
  field_simp
  ring

theorem surface_eq (K : Spin) (ε : ℝ) (hx : x ∈ interior) :
    IntervalIntegrable (EM.ring K (radialField K ε) x) volume 0 1 ∧
    surface K (radialField K ε) x 0 1 =
      (-8 * Real.pi * ε / K.a^2) * (2 * Real.log 2 - 1) := by
  have he : EqOn (EM.ring K (radialField K ε) x)
      (fun t => (-8 * Real.pi * ε / K.a^2) * shape t) positiveLabels :=
    fun _ ht => ring_eq K ε hx ht
  have hs : uIoc (0:ℝ) 1 = positiveLabels := uIoc_of_le zero_le_one
  refine ⟨(intervalIntegrable_congr (hs.symm ▸ he)).mpr
    ((on_interval shape_continuous zero_label wall_mem).const_mul _),?_⟩
  rw [← shape_integral, ← total.scale]
  exact total.congr he

theorem opposite_powers (K : Spin) (hx : x ∈ interior) :
    surface K (radialField K 1) x 0 1 < 0 ∧ 0 < surface K (radialField K (-1)) x 0 1 := by
  rw [(surface_eq K 1 hx).2, (surface_eq K (-1) hx).2]
  have he := log_two_bound
  have hp := Real.pi_pos
  have ha := K.pos
  constructor
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) zero_lt_one)
        (sq_pos_of_pos ha)) he
  rw [show (-8:ℝ) * Real.pi * (-1) = 8 * Real.pi by ring]
  positivity

end Kerr.Cone.Example
