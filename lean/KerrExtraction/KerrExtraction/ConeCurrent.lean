import KerrExtraction.Cone

/-!
# Direct Maxwell current of the conical family

The formulas use the matrix inverse and differentiation of densitized
Maxwell components. In this file J(t) denotes the scalar H(P(t)).
-/

noncomputable section

open Set Filter Topology Kerr.EM

namespace Kerr.Cone

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {z : Point} {v j : ℝ}

theorem dr_zero (K : Spin) {f : Scalar} {c : ℝ} (he : f =ᶠ[𝓝 z] fun _ => c) :
    dr K f z = 0 := by simp [dr, he.fderiv_eq]

theorem dt_zero {f : Scalar} {c : ℝ} (he : f =ᶠ[𝓝 z] fun _ => c) :
    dt f z = 0 := by simp [dt, he.fderiv_eq]

theorem angle_diff (hv : HasDerivAt V v z.2) :
    DifferentiableAt ℝ (fun u : Point => V u.2) z :=
  hv.differentiableAt.comp z differentiableAt_snd

theorem dt_weighted {c : ℝ → ℝ} (hc : DifferentiableAt ℝ (fun u : Point => c u.1) z)
    (hv : HasDerivAt V v z.2) :
    dt (fun u => c u.1 * V u.2) z = c z.1 * v :=
  (dt_deriv (x := z.1) (t := z.2) (hc.fun_mul (angle_diff hv))).unique (hv.const_mul (c z.1))

def timeCoeff (K : Spin) (x : ℝ) := -K.R (K.radius x) / (K.a * K.delta (K.radius x))
def axialCoeff (K : Spin) (x : ℝ) := -1 / K.delta (K.radius x)

theorem coefficients_diff (K : Spin) (hz : z ∈ openBox) :
    DifferentiableAt ℝ (fun u : Point => timeCoeff K u.1) z ∧
    DifferentiableAt ℝ (fun u : Point => axialCoeff K u.1) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  have hR : DifferentiableAt ℝ (fun u : Point => K.R (K.radius u.1)) z := by
    unfold Spin.R
    fun_prop
  have hΔ := polDelta_diff K hz
  have hn := (K.delta_pos (K.radius_ext hz.1)).ne'
  exact ⟨scalar_div hR.neg ((differentiableAt_const K.a).mul hΔ) (mul_ne_zero K.pos.ne' hn),
    scalar_div (differentiableAt_const _) hΔ hn⟩

namespace Matches

variable (h : Matches K V J F)
include h

theorem time_germs (hz : z ∈ openBox) :
    lifted K F 0 1 =ᶠ[𝓝 z] (fun _ => 0) ∧
    lifted K F 3 1 =ᶠ[𝓝 z] (fun _ => 0) ∧
    lifted K F 0 2 =ᶠ[𝓝 z] (fun u => timeCoeff K u.1 * V u.2) ∧
    lifted K F 3 2 =ᶠ[𝓝 z] (fun u => axialCoeff K u.1 * V u.2) := by
  have he : ∀ᶠ u in 𝓝 z, lifted K F 0 1 u = 0 ∧ lifted K F 3 1 u = 0 ∧
      lifted K F 0 2 u = timeCoeff K u.1 * V u.2 ∧
      lifted K F 3 2 u = axialCoeff K u.1 * V u.2 := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    simp only [lifted,h hu]
    exact killed (K.radius_ext hu.1) (Ioo_subset_Ioc_self hu.2) _ _
  exact ⟨he.mono (fun _ hu => hu.1), he.mono (fun _ hu => hu.2.1),
    he.mono (fun _ hu => hu.2.2.1), he.mono (fun _ hu => hu.2.2.2)⟩

theorem radial_germs (hz : z ∈ openBox) :
    lifted K F 1 1 =ᶠ[𝓝 z] (fun _ => 0) ∧
    lifted K F 2 1 =ᶠ[𝓝 z] (fun u => -J u.2) ∧
    lifted K F 1 2 =ᶠ[𝓝 z] (fun u => J u.2) ∧
    lifted K F 2 2 =ᶠ[𝓝 z] (fun _ => 0) := by
  have he : ∀ᶠ u in 𝓝 z, lifted K F 1 1 u = 0 ∧ lifted K F 2 1 u = -J u.2 ∧
      lifted K F 1 2 u = J u.2 ∧ lifted K F 2 2 u = 0 := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    simp only [lifted,h hu]
    exact orbit_entries (K.radius_ext hu.1) (Ioo_subset_Ioc_self hu.2) _ _
  exact ⟨he.mono (fun _ hu => hu.1), he.mono (fun _ hu => hu.2.1),
    he.mono (fun _ hu => hu.2.2.1), he.mono (fun _ hu => hu.2.2.2)⟩

theorem current_vector (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) :
    current K F z = ![timeCoeff K z.1 * v, j, 0, axialCoeff K z.1 * v] := by
  obtain ⟨h01,h31,h02,h32⟩ := h.time_germs hz
  obtain ⟨h11,h21,h12,h22⟩ := h.radial_germs hz
  obtain ⟨ht,ha⟩ := coefficients_diff K hz
  funext i
  rw [current_eq]
  fin_cases i
  · change dr K (lifted K F 0 1) z + dt (lifted K F 0 2) z = _
    rw [dr_zero K h01, zero_add, dt, h02.fderiv_eq]
    exact dt_weighted ht hv
  · change dr K (lifted K F 1 1) z + dt (lifted K F 1 2) z = _
    rw [dr_zero K h11, zero_add, dt, h12.fderiv_eq]
    exact (dt_deriv (x := z.1) (t := z.2) (angle_diff hj)).unique hj
  · change dr K (lifted K F 2 1) z + dt (lifted K F 2 2) z = _
    rw [dt_zero h22, add_zero, dr, h21.fderiv_eq]
    exact dr_angular K (f := fun t => -J t) (angle_diff hj).neg
  · change dr K (lifted K F 3 1) z + dt (lifted K F 3 2) z = _
    rw [dr_zero K h31, zero_add, dt, h32.fderiv_eq]
    exact dt_weighted ha hv

end Matches
end Kerr.Cone
