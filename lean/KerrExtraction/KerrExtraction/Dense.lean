import KerrExtraction.RadialPatch

/-!
# Radial variation is dense

The set where the radial magnetic flux derivative is nonzero is open
and dense in the open box. Its points may approach either end.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point}

theorem FluxChart.angular_of_zero (h : FluxChart K Y) (hz : z ∈ openBox)
    (h₀ : psiR Y =ᶠ[𝓝 z] fun _ => 0) :
    psi Y =ᶠ[𝓝 z] fun u => (Y z.1).P u.2 := by
  have he : ∀ᶠ u in 𝓝 (z.1,z.2), u ∈ openBox ∧ psiR Y u = 0 :=
    (openBox_open.eventually_mem hz).and h₀
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hz',hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hh : Ioo a b ×ˢ V ∈ 𝓝 (z.1,z.2) := mem_nhds_prod_iff.mpr
    ⟨Ioo a b,Ioo_mem_nhds hz'.1 hz'.2,V,hv,Subset.rfl⟩
  filter_upwards [hh] with u hu'
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => (Y y).P u.2) 0 x := by
    obtain ⟨⟨hx',ht'⟩,heq⟩ := hsub (show (x,u.2) ∈ U ×ˢ V from ⟨hi hx,hu'.2⟩)
    change (Y x).pr u.2 = 0 at heq
    simpa only [heq, mul_zero] using h.radial x hx' u.2 ht'
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun x => (Y x).P u.2) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hu'.1 hz'

def varying (Y : ℝ → Slice) := openBox ∩ {u | psiR Y u ≠ 0}

theorem EM.Magnetosphere.radial_variation (h : EM.Magnetosphere K Y F) :
    IsOpen (varying Y) ∧ openBox ⊆ closure (varying Y) := by
  constructor
  · refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    exact inter_mem (openBox_open.mem_nhds hz.1)
      ((h.grad_diff hz.1).1.continuousAt.eventually_ne hz.2)
  intro z hz
  rw [mem_closure_iff_frequently]
  intro hbad
  apply h.no_radial_patch hz (Y z.1).P
  apply h.chart.angular_of_zero hz
  filter_upwards [hbad,openBox_open.eventually_mem hz] with u hu hx
  exact not_ne_iff.mp fun hn => hu ⟨hx,hn⟩

end Kerr
