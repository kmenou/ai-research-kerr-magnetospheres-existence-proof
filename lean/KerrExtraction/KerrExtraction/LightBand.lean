import KerrExtraction.LightFactor
import KerrExtraction.ZeroBand

/-!
# Two distinguished light crossings and a magnetically dominated band

Along each positive flux label, including the wall, the co-rotating Killing
vector is spacelike near the two ends and timelike at the unique radius
where a/(r²+a²) = Ω. This gives one distinguished pair. Additional zeros
outside this pair are not excluded by a continuity argument.
-/

noncomputable section

open Set

namespace Kerr

def lightLine (K : Spin) (Y : ℝ → Slice) (Ω p x : ℝ) :=
  K.light (K.radius x) ((Y x).angle p) Ω

def cutLine (K : Spin) (Y : ℝ → Slice) (Ω p x : ℝ) :=
  K.lightC x ((Y x).angle p) Ω

variable {K : Spin} {Y : ℝ → Slice} {Ω x p : ℝ}

theorem cutLine_continuous (K : Spin) (Ω : ℝ)
    (ht : ContinuousOn (fun x => (Y x).angle p) labels) :
    ContinuousOn (cutLine K Y Ω p) labels := by
  unfold cutLine Spin.lightC Spin.A Spin.B Spin.spinTerm s
  fun_prop

theorem cutLine_zero (K : Spin) (Y : ℝ → Slice) (Ω p : ℝ) (hx : x ∈ interior) :
    cutLine K Y Ω p x = 0 ↔ lightLine K Y Ω p x = 0 := by
  rw [cutLine, K.lightC_eq hx, mul_eq_zero,
    or_iff_right (mul_pos (sq_pos_of_pos hx.1) (K.Z_pos _ _)).ne']
  rfl

theorem cutLine_pos (K : Spin) (Y : ℝ → Slice) (Ω p : ℝ) (hx : x ∈ interior) :
    0 < cutLine K Y Ω p x ↔ 0 < lightLine K Y Ω p x := by
  rw [cutLine, K.lightC_eq hx,
    mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos hx.1) (K.Z_pos _ _))]
  rfl

/-- The pair (u,v) is ordered in x = r₊/r, so u is the outer crossing. -/
theorem light_band_exists (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (hp : p ∈ positiveLabels) (hc : ContinuousOn (fun x => (Y x).angle p) labels)
    (hΩ : 0 < Ω) (hh : Ω < K.omegaH) :
    ∃ c u v, c ∈ interior ∧ K.radialRate c = Ω ∧
      ZeroBand (lightLine K Y Ω p) c u v := by
  obtain ⟨c, ⟨hci,hr⟩, _⟩ := K.unique_corotation hΩ hh
  obtain ⟨u,v,hb⟩ := zeroBand_exists hci (cutLine_continuous K Ω hc)
    (K.lightC_outer (ho.angle_positive hp) hΩ) (K.lightC_inner (hi.angle_positive hp) hh)
    (K.lightC_corotation hci hΩ hh hr _)
  have hu : u ∈ interior := ⟨hb.left_mem.1, hb.left_mem.2.trans hci.2⟩
  have hv : v ∈ interior := ⟨hci.1.trans hb.right_mem.1, hb.right_mem.2⟩
  exact ⟨c,u,v,hci,hr,hb.left_mem,hb.right_mem,
    (cutLine_zero _ _ _ _ hu).mp hb.left, (cutLine_zero _ _ _ _ hv).mp hb.right,
    fun x hx => (cutLine_pos K Y Ω p ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).mp (hb.pos _ hx)⟩

namespace EM.Magnetosphere

variable {F : Tensor} (h : Magnetosphere K Y F)
include h

theorem rotation_onLabel (hx : x ∈ interior) (hp : p ∈ positiveLabels) :
    rotation F (x,(Y x).angle p) = (loads K Y F).Ω p := by
  have hy := h.slices _ hx
  rw [h.rotation_eq hx (hy.angle_positive hp), hy.label_angle (Ioc_subset_Icc_self hp)]

theorem two_lights (hp : p ∈ positiveLabels) :
    let Ω := (loads K Y F).Ω p
    let k := lightLine K Y Ω p
    ∃ c u v, c ∈ interior ∧ K.radialRate c = Ω ∧ ZeroBand k c u v ∧
      (∀ d a b, d ∈ interior → K.radialRate d = Ω → ZeroBand k d a b →
        d = c ∧ a = u ∧ b = v) ∧
      ∀ x ∈ Icc u v, 0 < fieldSquare (K.metric (K.radius x) ((Y x).angle p))
        (F (x,(Y x).angle p)) := by
  obtain ⟨hw,hh⟩ := h.signed.rotation hp
  obtain ⟨c,u,v,hc,hr,hb⟩ := light_band_exists K h.infinity.regular
    h.horizon.regular hp (h.angle_continuous hp) hw hh
  refine ⟨c,u,v,hc,hr,hb,?_,?_⟩
  · intro d a b hd hd' hband
    have he := K.radialRate_strict.injOn (Ioo_subset_Icc_self hd)
      (Ioo_subset_Icc_self hc) (hd'.trans hr.symm)
    subst d
    exact ⟨rfl,hband.unique hb⟩
  intro x hx
  have hxi : x ∈ interior := ⟨hb.left_mem.1.trans_le hx.1, hx.2.trans_lt hb.right_mem.2⟩
  apply h.magnetic_of_light hxi ((h.slices _ hxi).angle_positive hp)
  rw [h.rotation_onLabel hxi hp]
  rcases hx.1.eq_or_lt with e | hlo
  · exact e ▸ hb.left.ge
  rcases hx.2.eq_or_lt with e | hhi
  · exact e.symm ▸ hb.right.ge
  exact (hb.pos x ⟨hlo,hhi⟩).le

end EM.Magnetosphere
end Kerr
