import KerrExtraction.ConeCurrent

/-!
# Maxwell equations in the conical sector

An independent verification with no axis hypotheses. The derivatives of
all covariant and densitized contravariant components exist in this sector.
-/

noncomputable section

open Set Filter Topology Matrix Kerr.EM

namespace Kerr

theorem form_diff {a b c d : Scalar} {z : Point}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z) (i j : Index) :
    DifferentiableAt ℝ (fun u => form (a u) (b u) (c u) (d u) i j) z := by
  fin_cases i <;> fin_cases j <;> simp [form_entries]
  all_goals
    first
    | exact ha
    | exact hb
    | exact hd
    | exact hc.mul ha
    | exact hc.mul hb

namespace Cone.Matches

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {z : Point} {v j : ℝ} (h : Matches K V J F)
include h

theorem differentiable (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) (k l : Index) :
    DifferentiableAt ℝ (component F k l) z := by
  have hd := polDelta_diff K hz
  have hs := polSin_diff z
  have hn := (mul_pos (K.delta_pos (K.radius_ext hz.1)) (s_pos
    (Ioo_subset_Ioc_self hz.2))).ne'
  have hu := scalar_div ((sigma_diff K hz).mul (angle_diff hj)) (hd.mul hs) hn
  have hw := angle_diff (z := z) (K.exceptional_deriv (Ioo_subset_Ioc_self hz.2))
  refine (form_diff (differentiableAt_const 0) (angle_diff hv) hw hu k l).congr_of_eventuallyEq ?_
  filter_upwards [openBox_open.mem_nhds hz] with u he
  rw [component,h he]
  rfl

theorem lifted_derivatives (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) (k l : Index) :
    DifferentiableAt ℝ (lifted K F k l) z :=
  lifted_diff_of_components hz (h.differentiable hz hv hj) k l

theorem closed (hz : z ∈ openBox) (hv : HasDerivAt V v z.2) : ClosedAt K F z := by
  have hs := (openBox_open.eventually_mem hz).mono fun _ hu => h.skew hu
  have he : ∀ᶠ u in 𝓝 z, component F 0 3 u = 0 ∧ component F 0 1 u = 0 ∧
      component F 1 3 u = 0 ∧ component F 2 3 u = V u.2 ∧
      component F 0 2 u = K.exceptional u.2 * V u.2 := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    simp [component,h hu,field,Spin.field,form_entries]
  apply cyclic_components (fun i j k => partialBL K i (component F j k) z)
    (skew_partial_of_germ K hs) (fun _ _ => partial_zero _ _ _)
    (fun _ _ => partial_three _ _ _)
  · intro i
    have h03 : component F 0 3 =ᶠ[𝓝 z] fun _ => 0 := he.mono (fun _ hu => hu.1)
    simp [partialBL, dr, dt, h03.fderiv_eq]
  · have h01 : component F 0 1 =ᶠ[𝓝 z] fun _ => 0 := he.mono (fun _ hu => hu.2.1)
    have h02 : component F 0 2 =ᶠ[𝓝 z] fun u => K.exceptional u.2 * V u.2 :=
      he.mono (fun _ hu => hu.2.2.2.2)
    rw [partial_one, partial_two, dt_zero h01, dr, h02.fderiv_eq]
    exact dr_angular K (f := fun t => K.exceptional t * V t)
      ((angle_diff (z := z) (K.exceptional_deriv (Ioo_subset_Ioc_self hz.2))).fun_mul
        (angle_diff hv))
  · have h13 : component F 1 3 =ᶠ[𝓝 z] fun _ => 0 := he.mono (fun _ hu => hu.2.2.1)
    have h23 : component F 2 3 =ᶠ[𝓝 z] fun u => V u.2 := he.mono (fun _ hu => hu.2.2.2.1)
    rw [partial_one, partial_two, dt_zero h13, dr, h23.fderiv_eq]
    exact dr_angular K (f := V) (angle_diff hv)

end Cone.Matches
end Kerr
