import KerrExtraction.FieldEquations

/-!
# Closure and field-line rotation

The two homogeneous Maxwell equations involving T and φ respectively
make the poloidal gradients of Ω and p parallel. Axis regularity rules
out an additional constant Tφ component.
-/

noncomputable section

open Set Filter Topology Matrix

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point} {x t : ℝ}

theorem dt_deriv {f : Scalar} (hf : DifferentiableAt ℝ f (x,t)) :
    HasDerivAt (fun u => f (x,u)) (dt f (x,t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (f := fun u : ℝ => (x,u)) (l := f)
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

theorem ClosedAt.emf (h : ClosedAt K F z) : dt (component F 0 3) z = 0 := by
  simpa only [exteriorDerivative, partial_two, partial_zero, partial_three, add_zero]
    using h 2 0 3

theorem FieldData.skew_deriv (h : FieldData K Y F) (hz : z ∈ openBox) (i j : Index) :
    dt (component F j i) z = -dt (component F i j) z := by
  have he : component F j i =ᶠ[𝓝 z] (-component F i j) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact h.skew_at hy.1 (Ioo_subset_Ioc_self hy.2) i j
  rw [dt, he.fderiv_eq, fderiv_neg, ContinuousLinearMap.neg_apply, dt]

namespace Solution

variable (h : Solution K Y F)
include h

theorem no_emf (hx : x ∈ interior) (ht : t ∈ labels) : F (x,t) 0 3 = 0 := by
  let f := fun u => F (x,u) 0 3
  have hd : ∀ u ∈ interior, HasDerivAt f 0 u := by
    intro u hu
    have hz : (x,u) ∈ openBox := ⟨hx, hu⟩
    rw [← (h.closed _ hz).emf]
    exact dt_deriv (h.differentiable _ hz 0 3)
  have he : EqOn f (fun _ => f reference) interior :=
    fun _ hu => const_on_interior hd hu reference_mem
  have hl : ∀ u ∈ labels, f u = f reference := fun _ hu =>
    extend_from_interior hu ((h.angular _ hx 0 3 _ hu).mono Ioo_subset_Icc_self)
      continuousWithinAt_const he
  exact (hl t ht).trans ((hl 0 zero_label).symm.trans (h.axis _ hx))

theorem angular_field (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    F (x,t) 0 1 = rotation F (x,t) * F (x,t) 1 3 ∧
    F (x,t) 0 2 = rotation F (x,t) * F (x,t) 2 3 := by
  have hd := h.degenerate x hx t ht
  rw [pfaffian4, h.no_emf hx (Ioc_subset_Icc_self ht), zero_mul, add_zero] at hd
  have hn := (h.positive hx ht).ne'
  rw [rotation, div_mul_cancel₀ _ hn, div_mul_eq_mul_div, eq_div_iff hn]
  exact ⟨sub_eq_zero.mp hd, rfl⟩

theorem curl_time (hz : z ∈ openBox) :
    dr K (component F 0 2) z = dt (component F 0 1) z := by
  have he := h.closed _ hz 1 0 2
  rw [exteriorDerivative, partial_one, partial_zero, partial_two,
    h.skew_deriv hz 0 1, add_zero, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem curl_flux (hz : z ∈ openBox) :
    dr K (component F 2 3) z = dt (component F 1 3) z := by
  have he := h.closed _ hz 1 2 3
  rw [exteriorDerivative, partial_one, partial_two, partial_three,
    h.skew_deriv hz 1 3, add_zero, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem rotation_parallel : AlongFlux K Y (rotation F) := by
  intro z hz
  have h₁ : component F 0 1 =ᶠ[𝓝 z] (rotation F * component F 1 3) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.angular_field hy.1 (Ioo_subset_Ioc_self hy.2)).1
  have h₂ : component F 0 2 =ᶠ[𝓝 z] (rotation F * component F 2 3) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.angular_field hy.1 (Ioo_subset_Ioc_self hy.2)).2
  have hc : dr K (rotation F * component F 2 3) z = dt (rotation F * component F 1 3) z := by
    rw [dr, ← h₂.fderiv_eq, dt, ← h₁.fderiv_eq]
    exact h.curl_time hz
  rw [dr_mul K (h.rotation_diff hz) (h.differentiable _ hz 2 3),
    dt_mul (h.rotation_diff hz) (h.differentiable _ hz 1 3), h.curl_flux hz] at hc
  obtain ⟨hr, ht⟩ := h.potential _ hz.1 _ (Ioo_subset_Icc_self hz.2)
  rw [← hr, ← ht]
  exact add_left_cancel hc

end Solution

/-- Algebraic reconstruction of all six components. -/
theorem form_of_entries {A : Mat} {pr pt Ω U : ℝ} (hs : Aᵀ = -A)
    (h01 : A 0 1 = Ω * pr) (h02 : A 0 2 = Ω * pt) (h03 : A 0 3 = 0)
    (h12 : A 1 2 = U) (h13 : A 1 3 = pr) (h23 : A 2 3 = pt) :
    A = form pr pt Ω U := by
  have he (i j : Index) : A j i = -A i j := congrArg (fun B : Mat => B i j) hs
  have hd (i : Index) : A i i = 0 := by linarith [he i i]
  rw [form_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hd, h01, h02, h03, h12, h13, h23, he 0 1, he 0 2, he 0 3, he 1 2, he 1 3, he 2 3]

theorem Solution.field_eq (h : Solution K Y F) (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    F (x,t) = K.field (K.radius x) t ((Y x).pr t) ((Y x).pt t)
      (rotation F (x,t)) (poloidal K F (x,t)) := by
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨hp, hv⟩ := h.potential _ hx _ ht'
  obtain ⟨ha, hb⟩ := h.angular_field hx ht
  rw [hp] at ha
  rw [hv] at hb
  apply form_of_entries (h.skew x hx t ht) ha hb (h.no_emf hx ht') _ hp hv
  have hσ := (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hx)) t).ne'
  have hΔ := (K.delta_pos (K.radius_ext hx)).ne'
  have hs := (s_pos ht).ne'
  simp only [poloidal]
  field_simp

end Kerr.EM

