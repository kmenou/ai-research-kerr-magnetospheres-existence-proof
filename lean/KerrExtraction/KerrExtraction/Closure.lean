import KerrExtraction.Representation

/-!
# Closedness of the stationary ansatz

The homogeneous Maxwell equations follow from the potential, a rotation
profile and the differentiability already included in FieldData.
-/

noncomputable section

open Set Filter Topology Matrix

namespace Kerr.EM

theorem cyclic_components (D : Index → Index → Index → ℝ)
    (hs : ∀ i j k, D i k j = -D i j k)
    (h₀ : ∀ j k, D 0 j k = 0) (h₃ : ∀ j k, D 3 j k = 0)
    (ht : ∀ i, D i 0 3 = 0) (he : D 1 0 2 = D 2 0 1)
    (hp : D 1 2 3 = D 2 1 3) (i j k : Index) :
    D i j k + D j k i + D k i j = 0 := by
  have hd (a b : Index) : D a b b = 0 := by linarith [hs a b b]
  have h10 (a : Index) := hs a 0 1
  have h20 (a : Index) := hs a 0 2
  have h30 (a : Index) := hs a 0 3
  have h21 (a : Index) := hs a 1 2
  have h31 (a : Index) := hs a 1 3
  have h32 (a : Index) := hs a 2 3
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [h₀,h₃,hd,h10,h20,h30,h21,h31,h32,ht,he,hp]

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {L : Loads} {z : Point}

theorem skew_partial_of_germ (K : Spin) (h : ∀ᶠ u in 𝓝 z, (F u)ᵀ = -F u) (i j k : Index) :
    partialBL K i (component F k j) z = -partialBL K i (component F j k) z := by
  have he : component F k j =ᶠ[𝓝 z] -component F j k := by
    filter_upwards [h] with u hu
    exact congrArg (fun A : Mat => A j k) hu
  simp only [partialBL, dr, dt, he.fderiv_eq, fderiv_neg,
    ContinuousLinearMap.neg_apply, neg_div]
  split_ifs <;> simp

theorem skew_partial (h : FieldData K Y F) (hz : z ∈ openBox) (i j k : Index) :
    partialBL K i (component F k j) z = -partialBL K i (component F j k) z :=
  skew_partial_of_germ K ((openBox_open.eventually_mem hz).mono
    fun _ hu => h.skew _ hu.1 _ (Ioo_subset_Ioc_self hu.2)) i j k

namespace Represented

variable (h : Represented K Y F L)
include h

theorem time_curl (hz : z ∈ openBox) :
    dr K (component F 0 2) z = dt (component F 0 1) z := by
  have h₁ : component F 0 1 =ᶠ[𝓝 z] rotation F * psiR Y := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    rw [Pi.mul_apply, h.omega_load hu, component, h.field_at hu, Spin.field, form_entries]
    rfl
  have h₂ : component F 0 2 =ᶠ[𝓝 z] rotation F * psiT Y := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    rw [Pi.mul_apply, h.omega_load hu, component, h.field_at hu, Spin.field, form_entries]
    rfl
  have he : dr K (rotation F * psiT Y) z = dt (rotation F * psiR Y) z := by
    obtain ⟨hr,hv⟩ := h.grad_diff hz
    obtain ⟨hw,hw'⟩ := h.omega_derivs hz
    rw [dr_mul K (h.rotation_diff hz) hv, dt_mul (h.rotation_diff hz) hr,
      hw, hw', h.mixed hz]
    ring
  rw [dr, dt, h₂.fderiv_eq, h₁.fderiv_eq]
  exact he

theorem closed (hz : z ∈ openBox) : ClosedAt K F z := by
  apply cyclic_components (fun i j k => partialBL K i (component F j k) z)
    (skew_partial h.toFieldData hz) (fun _ _ => partial_zero _ _ _)
    (fun _ _ => partial_three _ _ _)
  · intro i
    have he : component F 0 3 =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [openBox_open.mem_nhds hz] with u hu
      rw [component, h.field_at hu, Spin.field, form_entries]
      rfl
    simp [partialBL, dr, dt, he.fderiv_eq]
  · rw [partial_one, partial_two]
    exact h.time_curl hz
  · rw [partial_one, partial_two, dr, dt, (h.gradient_germ hz).1.fderiv_eq,
      (h.gradient_germ hz).2.fderiv_eq]
    exact h.mixed hz

end Represented
end Kerr.EM
