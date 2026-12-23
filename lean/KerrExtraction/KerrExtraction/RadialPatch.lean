import KerrExtraction.RadialPolynomial

/-!
# No exactly radial patch in an extracting field

On an open patch where the flux depends only on angle, angular derivatives
are also independent of radius. The polynomial obstruction applies without
an assumption of analyticity or behavior at either end of the patch.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point} {f : ℝ → ℝ}

theorem FluxChart.angular_germ (h : FluxChart K Y) (hz : z ∈ openBox)
    (he : psi Y =ᶠ[𝓝 z] fun u => f u.2) :
    psiR Y z = 0 ∧ psiT Y z = deriv f z.2 := by
  have h₁ : (fun x => (Y x).P z.2) =ᶠ[𝓝 z.1] fun _ => f z.2 :=
    he.comp_tendsto (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := z.2)))
  have h₂ : (Y z.1).P =ᶠ[𝓝 z.2] f :=
    he.comp_tendsto ((tendsto_const_nhds (x := z.1)).prodMk_nhds tendsto_id)
  have hd := (h.radial _ hz.1 _ hz.2).unique
    ((hasDerivAt_const _ (f z.2)).congr_of_eventuallyEq h₁)
  exact ⟨(mul_eq_zero.mp hd).resolve_left (K.drdx_ne hz.1),
    ((h.regular _ hz.1).derivative hz.2).deriv.symm.trans h₂.deriv_eq⟩

theorem EM.FieldData.angular_second (h : EM.FieldData K Y F) (hz : z ∈ openBox)
    (he : psi Y =ᶠ[𝓝 z] fun u => f u.2) :
    dr K (psiR Y) z = 0 ∧ dt (psiT Y) z = deriv (deriv f) z.2 := by
  have hm : ∀ᶠ u in 𝓝 z, psiR Y u = 0 ∧ psiT Y u = deriv f u.2 := by
    filter_upwards [he.eventuallyEq_nhds, openBox_open.eventually_mem hz] with u hu ho
    exact h.chart.angular_germ ho hu
  have hr : psiR Y =ᶠ[𝓝 z] fun _ => 0 := hm.mono (fun _ hu => hu.1)
  have ht : psiT Y =ᶠ[𝓝 z] fun u => deriv f u.2 := hm.mono (fun _ hu => hu.2)
  have ht' : (fun t => psiT Y (z.1,t)) =ᶠ[𝓝 z.2] deriv f :=
    ht.comp_tendsto ((tendsto_const_nhds (x := z.1)).prodMk_nhds tendsto_id)
  constructor
  · simp [dr,hr.fderiv_eq]
  exact (EM.dt_deriv (x := z.1) (t := z.2) (h.grad_diff hz).2).deriv.symm.trans ht'.deriv_eq

namespace EM.Solution

variable (h : Solution K Y F)
include h

theorem radial_residual (hz : z ∈ openBox)
    (he : psi Y =ᶠ[𝓝 z] fun u => f u.2) :
    let L := loads K Y F
    let p := f z.2
    K.rayResidual (K.radius z.1) z.2 (deriv f z.2) (deriv (deriv f) z.2)
      (L.Ω p) (deriv L.Ω p) (L.H p * deriv L.H p) = 0 := by
  obtain ⟨hr,ht⟩ := h.chart.angular_germ hz he
  obtain ⟨hr',ht'⟩ := h.angular_second hz he
  have hp : psi Y z = f z.2 := he.eq_of_nhds
  have hs := h.stream_zero hz
  rw [h.represented.expansion hz] at hs
  simp only [principal, coefficient, critical, orbitTerm, hp, hr, ht, hr', ht',
    K.dt_frozen hz, Spin.gradientSq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hs
  dsimp only [Spin.rayResidual]
  linear_combination hs

theorem exceptional_rate (hz : z ∈ openBox)
    (he : psi Y =ᶠ[𝓝 z] fun u => f u.2) :
    (loads K Y F).Ω (psi Y z) = 1 / (K.a * s z.2) := by
  let L := loads K Y F
  let p := f z.2
  let g : ℝ → ℝ := fun r => K.rayResidual r z.2 (deriv f z.2) (deriv (deriv f) z.2)
    (L.Ω p) (deriv L.Ω p) (L.H p * deriv L.H p)
  have hc : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hh : ∀ᶠ x in 𝓝 z.1, 0 < K.radius x ∧ g (K.radius x) = 0 := by
    filter_upwards [hc.eventually he.eventuallyEq_nhds,
      hc.eventually (openBox_open.eventually_mem hz)] with x hx hu
    exact ⟨K.radius_pos (Ioo_subset_Ioc_self hu.1), h.radial_residual hu hx⟩
  have hinj : Function.Injective K.radius := by
    intro x y heq
    simp only [Spin.radius, div_eq_mul_inv] at heq
    exact inv_injective (mul_left_cancel₀ K.rPlus_pos.ne' heq)
  have hi : Set.Infinite {r | 0 < r ∧ g r = 0} := by
    have hm := (infinite_of_mem_nhds z.1 hh).image hinj.injOn
    exact hm.mono (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have hv : 0 < deriv f z.2 := (h.chart.angular_germ hz he).2 ▸
    (show 0 < psiT Y z from (h.slices _ hz.1).pt_pos _ (Ioo_subset_Ioc_self hz.2))
  rw [show psi Y z = f z.2 from he.eq_of_nhds]
  exact K.radial_rate hz.2 hv hi

end EM.Solution

theorem EM.Magnetosphere.no_radial_patch (h : EM.Magnetosphere K Y F)
    (hz : z ∈ openBox) (f : ℝ → ℝ) :
    ¬ (psi Y =ᶠ[𝓝 z] fun u => f u.2) := by
  intro he
  obtain ⟨hΩ,hh⟩ := h.signed.rotation ((h.slices _ hz.1).positive (Ioo_subset_Ioc_self hz.2))
  have hp := K.slip_pos z.2 hΩ hh
  have hw := h.exceptional_rate hz he
  have hs := (s_pos (Ioo_subset_Ioc_self hz.2)).ne'
  have ha := K.pos.ne'
  have hv : K.slip z.2 ((loads K Y F).Ω (psi Y z)) = 0 := by
    rw [hw, Spin.slip]
    field_simp
    ring
  exact hp.ne' hv

end Kerr
