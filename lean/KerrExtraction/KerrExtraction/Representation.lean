import KerrExtraction.Gradient
import KerrExtraction.FirstIntegrals
import KerrExtraction.Lift

/-!
# Differentiating the first integrals

Represented fields have the usual stationary ansatz. No field equation
is included. On the open interval the derivatives of the two loads are
consequences of differentiability of F and the inverse angular map.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.EM

structure Represented (K : Spin) (Y : ℝ → Slice) (F : Tensor) (L : Loads) : Prop
    extends FieldData K Y F where
  field : ∀ x ∈ interior, ∀ t ∈ positiveLabels, F (x,t) = (Y x).F K L (K.radius x) t

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {L : Loads} {z : Point} {p : ℝ}

theorem Solution.represented (h : Solution K Y F) :
    Represented K Y F (loads K Y F) :=
  ⟨h.toFieldData,fun _ hx _ ht => h.representation hx ht⟩

theorem FieldData.load_diff (h : FieldData K Y F) {f : Scalar} {g : ℝ → ℝ}
    (hf : ∀ z ∈ openBox, DifferentiableAt ℝ f z) (he : EqOn f (g ∘ psi Y) openBox)
    (hp : p ∈ interior) : DifferentiableAt ℝ g p := by
  have hr := h.slices _ reference_mem
  have ha := (hr.angle_deriv (Ioo_subset_Ioc_self hp)).hasDerivAt (Icc_mem_nhds hp.1 hp.2)
  have hd := dt_deriv (x := reference) (t := (Y reference).angle p)
    (hf _ ⟨reference_mem, hr.angle_open hp⟩)
  have hc := (hd.comp p ha).differentiableAt
  refine (hc.hasDerivAt.congr_of_eventuallyEq (f₁ := g) ?_).differentiableAt
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with u hu
  exact ((he (show (reference,(Y reference).angle u) ∈ openBox from
    ⟨reference_mem,hr.angle_open hu⟩)).trans
      (congrArg g (hr.label_angle (Ioo_subset_Icc_self hu)))).symm

theorem FieldData.load_derivs (h : FieldData K Y F) {f : Scalar} {g : ℝ → ℝ}
    (hf : ∀ z ∈ openBox, DifferentiableAt ℝ f z) (he : EqOn f (g ∘ psi Y) openBox)
    (hz : z ∈ openBox) :
    dr K f z = deriv g (psi Y z) * psiR Y z ∧
    dt f z = deriv g (psi Y z) * psiT Y z := by
  have hp : psi Y z ∈ interior := (h.slices _ hz.1).open_image hz.2
  have hc := (h.load_diff hf he hp).hasDerivAt.comp_hasFDerivAt z (h.chart.differential hz)
  have he' : f =ᶠ[𝓝 z] g ∘ psi Y := (openBox_open.eventually_mem hz).mono fun _ hu => he hu
  rw [dr, dt, he'.fderiv_eq, hc.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, psiD_apply, mul_zero, mul_one,
    zero_add, add_zero]
  have hn := K.drdx_ne hz.1
  constructor
  · field_simp
  · trivial

namespace Represented

variable (h : Represented K Y F L)
include h

theorem field_at (hz : z ∈ openBox) :
    F z = K.field (K.radius z.1) z.2 (psiR Y z) (psiT Y z) (L.Ω (psi Y z)) (L.H (psi Y z)) :=
  h.field _ hz.1 _ (Ioo_subset_Ioc_self hz.2)

theorem omega_load : EqOn (rotation F) (L.Ω ∘ psi Y) openBox := by
  intro z hz
  have hn : psiT Y z ≠ 0 := ((h.slices _ hz.1).pt_pos _ (Ioo_subset_Ioc_self hz.2)).ne'
  rw [rotation, h.field_at hz, Spin.field, form_entries]
  exact mul_div_cancel_right₀ _ hn

theorem current_load : EqOn (poloidal K F) (L.H ∘ psi Y) openBox := by
  intro z hz
  have hσ := (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2).ne'
  have hΔ := (K.delta_pos (K.radius_ext hz.1)).ne'
  have hs := (s_pos (Ioo_subset_Ioc_self hz.2)).ne'
  rw [poloidal, h.field_at hz, Spin.field, form_entries]
  simp
  field_simp

theorem loads_diff (hp : p ∈ interior) :
    DifferentiableAt ℝ L.Ω p ∧ DifferentiableAt ℝ L.H p :=
  ⟨h.load_diff (fun _ hz => h.rotation_diff hz) h.omega_load hp,
    h.load_diff (fun _ hz => h.poloidal_diff hz) h.current_load hp⟩

theorem omega_derivs (hz : z ∈ openBox) :
    dr K (rotation F) z = deriv L.Ω (psi Y z) * psiR Y z ∧
    dt (rotation F) z = deriv L.Ω (psi Y z) * psiT Y z :=
  h.load_derivs (fun _ hu => h.rotation_diff hu) h.omega_load hz

theorem current_derivs (hz : z ∈ openBox) :
    dr K (poloidal K F) z = deriv L.H (psi Y z) * psiR Y z ∧
    dt (poloidal K F) z = deriv L.H (psi Y z) * psiT Y z :=
  h.load_derivs (fun _ hu => h.poloidal_diff hu) h.current_load hz

end Represented
end Kerr.EM
