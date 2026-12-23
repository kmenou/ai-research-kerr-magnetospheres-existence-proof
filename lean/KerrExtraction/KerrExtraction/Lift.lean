import KerrExtraction.FieldEquations

/-!
# Regularity of the Maxwell derivatives

The point derivatives defining the Maxwell current exist at every point
of the open box. This verifies that the use of the total function fderiv
in the coordinate equations has the classical meaning there.
-/

noncomputable section

open Set Filter Topology Matrix

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point}

def blMetric (K : Spin) (u : Point) := K.metric (K.radius u.1) u.2

theorem sigma_diff (K : Spin) (hz : z ∈ openBox) :
    DifferentiableAt ℝ (fun y : Point => K.sigma (K.radius y.1) y.2) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  unfold Spin.sigma Spin.R s
  fun_prop

theorem volume_diff (K : Spin) (hz : z ∈ openBox) :
    DifferentiableAt ℝ (fun y => Real.sqrt (-(blMetric K y).det)) z := by
  apply (sigma_diff K hz).congr_of_eventuallyEq
  filter_upwards [openBox_open.mem_nhds hz] with y hy
  exact K.volume_factor (K.radius_ext hy.1) (Ioo_subset_Ioc_self hy.2)

theorem circular_diff {a b c d e : Scalar}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z)
    (he : DifferentiableAt ℝ e z) (i j : Index) :
    DifferentiableAt ℝ (fun y => circular (a y) (b y) (c y) (d y) (e y) i j) z := by
  fin_cases i <;> fin_cases j <;> simp only [circular, Matrix.of_apply]
  all_goals first | exact ha | exact hb | exact hc | exact hd | exact he | exact differentiableAt_const _

theorem inverse_diff (K : Spin) (hz : z ∈ openBox) (i j : Index) :
    DifferentiableAt ℝ (fun y => (blMetric K y)⁻¹ i j) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  have hs : DifferentiableAt ℝ (fun u : Point => s u.2) z := by unfold s; fun_prop
  have hR : DifferentiableAt ℝ (fun u : Point => K.R (K.radius u.1)) z := by
    unfold Spin.R
    fun_prop
  have hD : DifferentiableAt ℝ (fun u : Point => K.delta (K.radius u.1)) z := by
    unfold Spin.delta
    fun_prop
  have hσ := sigma_diff K hz
  have hn := (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2).ne'
  have hΔ : -K.delta (K.radius z.1) * s z.2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (K.delta_pos (K.radius_ext hz.1)).ne')
      (s_pos (Ioo_subset_Ioc_self hz.2)).ne'
  have ha : DifferentiableAt ℝ (fun u : Point => K.gφφ (K.radius u.1) u.2) z := by
    unfold Spin.gφφ
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hn)
  have hb : DifferentiableAt ℝ (fun u : Point => -K.gTφ (K.radius u.1) u.2) z := by
    unfold Spin.gTφ
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hn)
  have hc : DifferentiableAt ℝ (fun u : Point => K.gTT (K.radius u.1) u.2) z := by
    unfold Spin.gTT
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hn)
  have hf := hD.neg.fun_mul hs
  have he := circular_diff (scalar_div ha hf hΔ) (scalar_div hb hf hΔ) (scalar_div hc hf hΔ)
    (scalar_div hD hσ hn) (scalar_div hs hσ hn) i j
  apply he.congr_of_eventuallyEq
  filter_upwards [openBox_open.mem_nhds hz] with y hy
  rw [blMetric, K.inv_metric (K.radius_ext hy.1) (Ioo_subset_Ioc_self hy.2)]
  rfl

theorem lifted_diff_of_components (hz : z ∈ openBox)
    (h : ∀ i j, DifferentiableAt ℝ (component F i j) z) (i j : Index) :
    DifferentiableAt ℝ (lifted K F i j) z := by
  have hf := inverse_diff K hz
  have hm (k : Index) : DifferentiableAt ℝ
      (fun y => ∑ m, (blMetric K y)⁻¹ i m * F y m k) z :=
    DifferentiableAt.fun_sum (fun m _ => (hf i m).fun_mul (h m k))
  have hg := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun k _ => (hm k).fun_mul (hf j k))
  unfold lifted
  simp only [Spin.densitize, Matrix.smul_apply, smul_eq_mul, raiseBoth,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact (volume_diff K hz).mul hg

theorem FieldData.lifted_diff (h : FieldData K Y F) (hz : z ∈ openBox) (i j : Index) :
    DifferentiableAt ℝ (lifted K F i j) z :=
  lifted_diff_of_components hz (h.differentiable z hz) i j

end Kerr.EM

