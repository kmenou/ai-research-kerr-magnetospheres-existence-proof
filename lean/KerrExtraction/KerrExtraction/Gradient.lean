import KerrExtraction.Differential
import KerrExtraction.Bianchi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Equality of mixed derivatives

The gradient components of the potential are entries of F. Consequently
the gradient itself is differentiable on the open box. Symmetry of the
second derivative gives the flux curl identity without invoking dF = 0.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point}

theorem dr_deriv {f : Scalar} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun x => f (x,z.2)) (fderiv ℝ f z (1,0)) z.1 :=
  hf.hasFDerivAt.comp_hasDerivAt z.1 (f := fun x : ℝ => (x,z.2)) (l := f)
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem dr_angular (K : Spin) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ (fun u : Point => f u.2) z) :
    dr K (fun u => f u.2) z = 0 := by
  rw [dr, (dr_deriv hf).unique (hasDerivAt_const z.1 (f z.2)), zero_div]

theorem dt_radial {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ (fun u : Point => f u.1) z) :
    dt (fun u => f u.1) z = 0 :=
  (EM.dt_deriv (x := z.1) (t := z.2) hf).unique (hasDerivAt_const z.2 (f z.1))

namespace EM.FieldData

variable (h : FieldData K Y F)
include h

theorem gradient_germ (hz : z ∈ openBox) :
    component F 1 3 =ᶠ[𝓝 z] psiR Y ∧ component F 2 3 =ᶠ[𝓝 z] psiT Y := by
  constructor <;> filter_upwards [openBox_open.mem_nhds hz] with u hu
  · exact (h.potential _ hu.1 _ (Ioo_subset_Icc_self hu.2)).1
  · exact (h.potential _ hu.1 _ (Ioo_subset_Icc_self hu.2)).2

theorem grad_diff (hz : z ∈ openBox) :
    DifferentiableAt ℝ (psiR Y) z ∧ DifferentiableAt ℝ (psiT Y) z :=
  ⟨(h.gradient_germ hz).1.differentiableAt_iff.mp (h.differentiable z hz 1 3),
    (h.gradient_germ hz).2.differentiableAt_iff.mp (h.differentiable z hz 2 3)⟩

theorem mixed (hz : z ∈ openBox) :
    dr K (psiT Y) z = dt (psiR Y) z := by
  let c : Scalar := fun u => K.drdx u.1
  have h₁ : DifferentiableAt ℝ c z := by
    have hn := hz.1.1.ne'
    unfold c Spin.drdx
    fun_prop (disch := positivity)
  have ht : dt c z = 0 := dt_radial (f := K.drdx) h₁
  have hd : ∀ᶠ y in 𝓝 z, HasFDerivAt (psi Y) (psiD K Y y) y :=
    Eventually.mono (openBox_open.mem_nhds hz) (fun _ hy => h.chart.differential hy)
  obtain ⟨hr,hv⟩ := h.grad_diff hz
  have h₂ := ((h₁.mul hr).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hv.hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have he := second_derivative_symmetric_of_eventually_of_real hd h₂ (1,0) (0,1)
  change fderiv ℝ (c * psiR Y) z (1,0) * 0 + fderiv ℝ (psiT Y) z (1,0) * 1 =
    dt (c * psiR Y) z * 1 + dt (psiT Y) z * 0 at he
  simp only [mul_zero, mul_one, zero_add, add_zero] at he
  rw [dt_mul h₁ hr, ht, mul_zero, add_zero] at he
  rw [dr, he, show c z = K.drdx z.1 from rfl, mul_div_cancel_left₀ _ (K.drdx_ne hz.1)]

end EM.FieldData
end Kerr
