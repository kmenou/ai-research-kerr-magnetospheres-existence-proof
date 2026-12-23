import KerrExtraction.Bianchi
import KerrExtraction.Flux

/-!
# The azimuthal force law and reconstruction of the loads

The poloidal current function is √(−g) F^{rt}. Its level sets follow the
magnetic surfaces by the φ component of Fᵢⱼ Jʲ = 0. Combining this with
the homogeneous Maxwell equations gives both loads in the exterior.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point} {x t : ℝ}

theorem FieldData.current_orbit (h : FieldData K Y F) (hz : z ∈ openBox) :
    current K F z 1 = dt (poloidal K F) z ∧ current K F z 2 = -dr K (poloidal K F) z := by
  have h11 : lifted K F 1 1 =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.lift_orbit hy).1
  have h12 : lifted K F 1 2 =ᶠ[𝓝 z] poloidal K F := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.lift_orbit hy).2.1
  have h21 : lifted K F 2 1 =ᶠ[𝓝 z] (-poloidal K F) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.lift_orbit hy).2.2.1
  have h22 : lifted K F 2 2 =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [openBox_open.mem_nhds hz] with y hy
    exact (h.lift_orbit hy).2.2.2
  simp only [current_eq, dr, dt, h11.fderiv_eq, h12.fderiv_eq,
    h21.fderiv_eq, h22.fderiv_eq, fderiv_neg, fderiv_fun_const,
    Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.neg_apply,
    zero_div, zero_add, add_zero, neg_div, and_self]

theorem Solution.poloidal_parallel (h : Solution K Y F) :
    AlongFlux K Y (poloidal K F) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have hp := Ioo_subset_Ioc_self ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hr, hv⟩ := h.potential x hx t ht'
  have hz : (x,t) ∈ openBox := ⟨hx,ht⟩
  have hf := h.force_free _ hz 3
  obtain ⟨h1, h2⟩ := h.current_orbit hz
  rw [Fin.sum_univ_four, h.diagonal hx hp 3, h.skew_at hx hp 0 3, h.no_emf hx ht',
    h.skew_at hx hp 1 3, h.skew_at hx hp 2 3, hr, hv, h1, h2] at hf
  dsimp only
  linarith only [hf]

namespace FieldData

variable (h : FieldData K Y F)
include h

theorem rotation_continuous (hx : x ∈ interior) :
    ContinuousOn (fun t => rotation F (x,t)) positiveLabels :=
  ((h.angular _ hx 0 2).mono Ioc_subset_Icc_self).div
    ((h.angular _ hx 2 3).mono Ioc_subset_Icc_self) (fun _ ht => (h.positive hx ht).ne')

theorem poloidal_continuous (hx : x ∈ interior) :
    ContinuousOn (fun t => poloidal K F (x,t)) labels := by
  have hc : Continuous (fun t => K.delta (K.radius x) * s t / K.sigma (K.radius x) t) := by
    exact Continuous.div (by unfold s; fun_prop) (by unfold Spin.sigma s; fun_prop)
      (fun u => (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hx)) u).ne')
  exact hc.continuousOn.mul (h.angular _ hx 1 2)

theorem reference_continuous (ha : 0 < (Y reference).pt 0) :
    ContinuousOn (fun t => rotation F (reference,t)) labels := by
  apply (h.angular reference reference_mem 0 2).div (h.angular reference reference_mem 2 3)
  intro t ht
  rcases ht.1.eq_or_lt with he | hpos
  · subst t
    rw [(h.potential reference reference_mem 0 zero_label).2]
    exact ha.ne'
  exact (h.positive reference_mem ⟨hpos,ht.2⟩).ne'

end FieldData

/-- Evaluation on a single sphere. The constancy theorem justifies using this
pair of functions at every radius. -/
def loads (K : Spin) (Y : ℝ → Slice) (F : Tensor) : Loads :=
  ⟨profile Y (rotation F), profile Y (poloidal K F)⟩

namespace Solution

variable (h : Solution K Y F)
include h

theorem rotation_eq (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    rotation F (x,t) = (loads K Y F).Ω ((Y x).P t) :=
  h.chart.factors (fun _ hz => h.rotation_diff hz) h.rotation_parallel
    (fun _ hu => h.rotation_continuous hu) hx ht

theorem poloidal_eq (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    poloidal K F (x,t) = (loads K Y F).H ((Y x).P t) :=
  h.chart.factors (fun _ hz => h.poloidal_diff hz) h.poloidal_parallel
    (fun _ hu => (h.poloidal_continuous hu).mono Ioc_subset_Icc_self) hx ht

theorem continuous_loads (ha : 0 < (Y reference).pt 0) : (loads K Y F).ContinuousLoads :=
  ⟨h.chart.profile_continuous (h.reference_continuous ha),
    h.chart.profile_continuous (h.poloidal_continuous reference_mem)⟩

theorem current_axis : (loads K Y F).H 0 = 0 := by
  change poloidal K F (reference, (Y reference).angle 0) = 0
  rw [(h.slices _ reference_mem).angle_axis]
  simp [poloidal, s]

/-- The entire two-form. Neither load was supplied in the hypotheses. -/
theorem representation (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    F (x,t) = (Y x).F K (loads K Y F) (K.radius x) t := by
  rw [h.field_eq hx ht, h.rotation_eq hx ht, h.poloidal_eq hx ht]
  rfl

end Solution

end Kerr.EM

