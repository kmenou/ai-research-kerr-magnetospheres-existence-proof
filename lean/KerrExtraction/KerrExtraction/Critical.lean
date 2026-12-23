import KerrExtraction.PartialLight
import KerrExtraction.LightBand

/-!
# The first-order equation at light surfaces

First expand the stream numerator into a second-order part multiplied
by the light factor and a first-order expression. The latter must vanish
on each of the distinguished crossings away from the wall.
-/

noncomputable section

open Set

namespace Kerr

def principal (K : Spin) (Y : ℝ → Slice) (z : Point) :=
  K.delta (K.radius z.1) * dr K (psiR Y) z + s z.2 * dt (psiT Y) z

def critical (K : Spin) (Y : ℝ → Slice) (L : Loads) (z : Point) :=
  let r := K.radius z.1
  let p := psi Y z
  let k₀ := frozen K (L.Ω p)
  K.delta r * dr K k₀ z * psiR Y z + s z.2 * dt k₀ z * psiT Y z -
    orbitTerm K Y L z * deriv L.Ω p * K.gradientSq r z.2 (psiR Y z) (psiT Y z) +
    K.sigma r z.2 * L.H p * deriv L.H p

namespace EM

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {F : Tensor} {z : Point}
  {p x : ℝ}

theorem Represented.expansion (h : Represented K Y F L) (hz : z ∈ openBox) :
    stream K Y L z = coefficient K Y L z * principal K Y z + critical K Y L z := by
  obtain ⟨hr,ht⟩ := h.grad_diff hz
  obtain ⟨kr,kt⟩ := h.light_derivs hz
  have hd := h.coefficient_diff hz
  dsimp only [stream, principal, critical]
  rw [dr_mul K hd hr, dt_mul hd ht, kr, kt, Spin.gradientSq]
  ring

theorem Represented.light_iff (h : Represented K Y F L) (hz : z ∈ openBox)
    (hk : coefficient K Y L z = 0) :
    ForceFreeAt K F z ↔ critical K Y L z = 0 := by
  rw [h.force_free_iff hz, h.expansion hz, hk, zero_mul, zero_add]

theorem Solution.critical_zero (h : Solution K Y F) (hz : z ∈ openBox)
    (hk : coefficient K Y (loads K Y F) z = 0) :
    critical K Y (loads K Y F) z = 0 :=
  (h.represented.light_iff hz hk).mp (h.force_free _ hz)

theorem Solution.critical_onLabel (h : Solution K Y F) (hp : p ∈ interior)
    (hx : x ∈ interior) (hl : lightLine K Y ((loads K Y F).Ω p) p x = 0) :
    critical K Y (loads K Y F) (x,(Y x).angle p) = 0 := by
  have hy := h.slices _ hx
  apply h.critical_zero ⟨hx,hy.angle_open hp⟩
  simp only [coefficient, psi, hy.label_angle (Ioo_subset_Icc_self hp)]
  exact hl

theorem Magnetosphere.light_conditions (h : Magnetosphere K Y F) (hp : p ∈ interior) :
    let L := loads K Y F
    let k := lightLine K Y (L.Ω p) p
    let C := fun x => critical K Y L (x,(Y x).angle p)
    ∃ c u v, c ∈ interior ∧ K.radialRate c = L.Ω p ∧
      ZeroBand k c u v ∧ C u = 0 ∧ C v = 0 := by
  obtain ⟨c,u,v,hc,hr,hb,_⟩ := h.two_lights (Ioo_subset_Ioc_self hp)
  exact ⟨c,u,v,hc,hr,hb,
    h.critical_onLabel hp ⟨hb.left_mem.1, hb.left_mem.2.trans hc.2⟩ hb.left,
    h.critical_onLabel hp ⟨hc.1.trans hb.right_mem.1, hb.right_mem.2⟩ hb.right⟩

end EM
end Kerr
