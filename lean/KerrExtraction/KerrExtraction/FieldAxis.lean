import KerrExtraction.AxisResidue
import KerrExtraction.MaxwellEnds

/-!
# The ingoing and outgoing components on the axis

At a fixed exterior radius the given tensor components are continuous
in the angular coordinate all the way to the axis. The angular limit
thus gives the value of the transformed component there.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.EM

def axisXT (K : Spin) (F : Tensor) (ε x : ℝ) :=
  pull (K.jacobian ε x) (F (x,0)) 1 2

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x z ε : ℝ}

theorem FieldData.pull_angular (h : FieldData K Y F) (hx : x ∈ interior) (J : Mat) (i j : Index) :
    ContinuousOn (fun t => pull J (F (x,t)) i j) labels := by
  simp only [pull, Matrix.mul_apply]
  apply continuousOn_finset_sum
  intro k _
  apply ContinuousOn.mul _ continuousOn_const
  apply continuousOn_finset_sum
  exact fun l _ => continuousOn_const.mul (h.angular _ hx l k)

namespace Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem axis_component (hx : x ∈ interior) (hz : z ∈ labels) (hp : 0 < (Y z).pt 0)
    (hd : ∀ p ∈ positiveLabels, defect K Y (loads K Y F) ε p z = 0) :
    axisXT K F ε x * (x^2 * K.A x) =
      -K.rPlus * ε * ((K.spinTerm x - K.radialRate z * K.B x) * (Y x).pt 0) := by
  haveI := positive_at_axis
  have ht := chart_polar_limit hx (h.slices _ hx) (h.all_slices _ hz) hp h.signed hd
  have hf := h.pull_angular hx (K.jacobian ε x) 1 2
  have hc := (((hf _ zero_label).mono Ioc_subset_Icc_self).tendsto).mul_const (x^2 * K.A x)
  refine tendsto_nhds_unique_of_eventuallyEq hc ht ?_
  filter_upwards [self_mem_nhdsWithin] with t hu
  rw [h.representation hx hu]
  rfl

theorem ingoing_axis (hx : x ∈ interior) (hp : 0 < (Y 1).pt 0) :
    (1 - K.b*x) * axisXT K F 1 x =
      K.a * (1+x) * (Y x).pt 0 / (2*x^2) := by
  have ha := h.axis_component hx wall_mem hp (fun _ hu => defect_inner h.signed hu)
  rw [K.radialRate_one, K.spinTerm_eq, Spin.B, Spin.A] at ha
  have hω : 2 * K.rPlus * K.omegaH = K.a := by
    unfold Spin.omegaH Spin.d
    have hr := K.rPlus_pos.ne'
    field_simp
  apply mul_left_cancel₀ (sub_pos.mpr hx.2).ne'
  rw [← mul_div_assoc, eq_div_iff (mul_pos zero_lt_two (sq_pos_of_pos hx.1)).ne']
  linear_combination 2 * ha + (1-x^2) * (Y x).pt 0 * hω

theorem outgoing_axis (hx : x ∈ interior) (hp : 0 < (Y 0).pt 0) :
    K.A x * axisXT K F (-1) x = K.d * (Y x).pt 0 := by
  have ha := h.axis_component hx zero_label hp (fun _ hu => defect_outer h.signed hu)
  rw [K.radialRate_zero, Spin.spinTerm, zero_mul, sub_zero] at ha
  have hr := K.rPlus_pos.ne'
  have hn := hx.1.ne'
  unfold Spin.d
  field_simp at ha ⊢
  linarith

/-- No boundedness on bands is needed for the obstruction along the axis. -/
theorem ingoing_axis_limit (hp : 0 < (Y 1).pt 0)
    (hv : Tendsto (fun x => (Y x).pt 0) (𝓝[interior] 1) (𝓝 ((Y 1).pt 0))) :
    Tendsto (fun x => (1 - K.b*x) * axisXT K F 1 x) (𝓝[interior] 1)
      (𝓝 (K.a * (Y 1).pt 0)) := by
  have hx := (tendsto_id (x := 𝓝 (1:ℝ))).mono_left (nhdsWithin_le_nhds (s := interior))
  have ht := ((((hx.const_add 1).const_mul K.a).mul hv).div
    ((hx.pow 2).const_mul 2) (by norm_num))
  rw [show K.a * (1+1) * (Y 1).pt 0 / (2 * 1^2) = K.a * (Y 1).pt 0 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hu
  exact (h.ingoing_axis hu hp).symm

theorem extremal_axis (he : K.a = 1) (hp : 0 < (Y 1).pt 0)
    (hv : Tendsto (fun x => (Y x).pt 0) (𝓝[interior] 1) (𝓝 ((Y 1).pt 0))) :
    Tendsto (fun x => (1-x) * axisXT K F 1 x) (𝓝[interior] 1) (𝓝 ((Y 1).pt 0)) ∧
    ¬ BoundedAtEnd 1 (axisXT K F 1) := by
  have ht := h.ingoing_axis_limit hp hv
  simp only [K.b_eq_one_iff.mpr he, he, one_mul] at ht
  refine ⟨ht, ?_⟩
  rintro ⟨C,hb⟩
  haveI := radial_neBot wall_mem
  have hx := (tendsto_id (x := 𝓝 (1:ℝ))).mono_left (nhdsWithin_le_nhds (s := interior))
  have hl := hx.const_sub 1
  rw [sub_self] at hl
  have hm := bdd_le_mul_tendsto_zero' C hb hl
  apply hp.ne'
  exact tendsto_nhds_unique ht (hm.congr fun _ => mul_comm _ _)

theorem subextreme_axis (he : K.a < 1) (hp : 0 < (Y 1).pt 0)
    (hv : Tendsto (fun x => (Y x).pt 0) (𝓝[interior] 1) (𝓝 ((Y 1).pt 0))) :
    Tendsto (axisXT K F 1) (𝓝[interior] 1) (𝓝 (K.a * (Y 1).pt 0 / (1 - K.b))) := by
  have hB := lt_of_le_of_ne K.b_le_one (K.b_eq_one_iff.not.mpr he.ne)
  have hx := (tendsto_id (x := 𝓝 (1:ℝ))).mono_left (nhdsWithin_le_nhds (s := interior))
  have hn := (hx.const_mul K.b).const_sub 1
  rw [mul_one] at hn
  apply ((h.ingoing_axis_limit hp hv).div hn (sub_pos.mpr hB).ne').congr'
  filter_upwards [self_mem_nhdsWithin] with x hu
  exact mul_div_cancel_left₀ _ (sub_pos.mpr
    ((mul_le_of_le_one_right K.b_pos.le hu.2.le).trans_lt hB)).ne'

end Magnetosphere
end Kerr.EM

