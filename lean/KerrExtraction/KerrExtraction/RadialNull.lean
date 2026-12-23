import KerrExtraction.RadialBalance

/-!
# Rigidity of globally radial fields with a regular axis

An exceptional radial solution in the component class of this project
has P_t = 0 at the pole. The integration constant vanishes there. The
entire field is therefore null throughout the open box.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def Radial (Y : ℝ → Slice) : Prop := ∀ z ∈ openBox, psiR Y z = 0

namespace EM.Solution

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x t : ℝ} {z : Point}
  (h : Solution K Y F) (hr : Radial Y)

theorem radial_germ (hr : Radial Y) (hz : z ∈ openBox) : psiR Y =ᶠ[𝓝 z] fun _ => 0 :=
  (openBox_open.eventually_mem hz).mono hr

include h hr

theorem radial_speed (hz : z ∈ openBox) :
    (loads K Y F).Ω (psi Y z) = K.exceptional z.2 :=
  h.exceptional_rate hz (h.chart.angular_of_zero hz (radial_germ hr hz))

theorem radial_speed_germ (hz : z ∈ openBox) :
    (loads K Y F).Ω ∘ (Y z.1).P =ᶠ[𝓝 z.2] K.exceptional := by
  filter_upwards [Ioo_mem_nhds hz.2.1 hz.2.2] with t ht
  exact h.radial_speed hr (show (z.1,t) ∈ openBox from ⟨hz.1,ht⟩)

theorem radial_axis (hx : x ∈ interior) : (Y x).pt 0 = 0 := by
  have hy := h.slices _ hx
  have hc : ContinuousOn (fun t => K.a * s t * F (x,t) 0 2) labels :=
    (continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))).mul
      (h.angular _ hx 0 2)
  have he : EqOn (Y x).pt (fun t => K.a * s t * F (x,t) 0 2) interior := by
    intro t ht
    have hz : (x,t) ∈ openBox := ⟨hx,ht⟩
    have hn := (mul_pos K.pos (s_pos (Ioo_subset_Ioc_self ht))).ne'
    have hw := h.radial_speed hr hz
    dsimp only
    rw [h.represented.field_at hz, hw, Spin.field, form_entries, Spin.exceptional]
    change _ = K.a * s t * (1 / (K.a * s t) * (Y x).pt t)
    rw [← mul_assoc, mul_div_cancel₀ _ hn, one_mul]
  have ha := extend_from_interior zero_label
    ((hy.continuous_pt _ zero_label).mono Ioo_subset_Icc_self)
    ((hc _ zero_label).mono Ioo_subset_Icc_self) he
  simpa [s] using ha

theorem radial_balance_zero (hx : x ∈ interior) (ht : t ∈ labels) :
    radialBalance K Y (loads K Y F) x t = 0 := by
  have hy := h.slices _ hx
  let B := radialBalance K Y (loads K Y F) x
  have hb : ContinuousOn B labels := by
    have hc := h.loads_at_positive.2.comp hy.continuous hy.maps
    exact (hc.pow 2).sub ((hy.continuous_pt.pow 2).div_const _)
  have hz : B 0 = 0 := by
    simp [B, radialBalance, hy.axis, h.current_axis, h.radial_axis hr hx]
  have hd : ∀ u ∈ interior, HasDerivAt B 0 u := by
    intro u hu
    have hm : (x,u) ∈ openBox := ⟨hx,hu⟩
    exact (h.represented.radial_iff hm (radial_germ hr hm)
      (h.radial_speed_germ hr hm)).mp (h.force_free _ hm)
  have hh (y : ℝ) (hm : y ∈ labels) : B y = B reference :=
    extend_from_interior (f := B) (g := fun _ => B reference) hm
      ((hb _ hm).mono Ioo_subset_Icc_self) continuousWithinAt_const
      (fun _ hu => const_on_interior hd hu reference_mem)
  exact (hh _ ht).trans ((hh _ zero_label).symm.trans hz)

theorem radial_null (hz : z ∈ openBox) : fieldSquare (blMetric K z) (F z) = 0 := by
  have he := h.represented.radial_invariant hz (hr _ hz) (h.radial_speed hr hz)
  rw [h.radial_balance_zero hr hz.1 (Ioo_subset_Icc_self hz.2)] at he
  have hn := (mul_pos (K.delta_pos (K.radius_ext hz.1)) (s_pos
    (Ioo_subset_Ioc_self hz.2))).ne'
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by norm_num))).resolve_left hn

end EM.Solution
end Kerr
