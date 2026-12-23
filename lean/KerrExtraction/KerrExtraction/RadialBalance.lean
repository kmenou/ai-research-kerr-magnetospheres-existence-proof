import KerrExtraction.Exceptional

/-!
# A radial first integral and the magnetic invariant

The sign of the integration constant is exactly the magnetic sign in
the open exterior. We keep this local statement independent of the axis.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def radialBalance (K : Spin) (Y : ℝ → Slice) (L : Loads) (x t : ℝ) :=
  L.H ((Y x).P t) ^ 2 - (Y x).pt t ^ 2 / K.a^2

namespace EM.Represented

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {F : Tensor} {z : Point}
  (h : Represented K Y F L)
include h

theorem balance_deriv (hz : z ∈ openBox) :
    let p := psi Y z
    HasDerivAt (radialBalance K Y L z.1)
      (2 * psiT Y z * (L.H p * deriv L.H p - dt (psiT Y) z / K.a^2)) z.2 := by
  have hy := h.slices _ hz.1
  have hd := (h.loads_diff (hy.open_image hz.2)).2.hasDerivAt.comp _ (hy.derivative hz.2)
  have hv := dt_deriv (x := z.1) (t := z.2) (h.grad_diff hz).2
  have hb := (hd.fun_pow 2).fun_sub ((hv.fun_pow 2).div_const (K.a^2))
  dsimp only
  convert hb using 1
  simp only [psi, psiT, Function.comp_apply]
  ring

theorem radial_stream (hz : z ∈ openBox)
    (hr : psiR Y =ᶠ[𝓝 z] fun _ => 0)
    (hw : L.Ω ∘ (Y z.1).P =ᶠ[𝓝 z.2] K.exceptional) :
    let p := psi Y z
    stream K Y L z = K.sigma (K.radius z.1) z.2 *
      (L.H p * deriv L.H p - dt (psiT Y) z / K.a^2) := by
  have ht := Ioo_subset_Ioc_self hz.2
  have hx := K.radius_pos (Ioo_subset_Ioc_self hz.1)
  have hv : psiR Y z = 0 := hr.eq_of_nhds
  have hr' : dr K (psiR Y) z = 0 := by simp [dr,hr.fderiv_eq]
  have hy := h.slices _ hz.1
  have hΩ : L.Ω (psi Y z) = K.exceptional z.2 := hw.eq_of_nhds
  have hm : deriv L.Ω (psi Y z) * psiT Y z = -ds z.2 / (K.a * s z.2^2) :=
    ((h.loads_diff (hy.open_image hz.2)).1.hasDerivAt.comp _ (hy.derivative hz.2)).unique
      ((K.exceptional_deriv ht).congr_of_eventuallyEq hw)
  dsimp only
  rw [← K.exceptional_residual hx ht hm, h.expansion hz]
  simp only [principal, coefficient, critical, orbitTerm, hΩ, hv, hr', K.dt_frozen hz,
    Spin.gradientSq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Spin.rayResidual]
  ring

theorem radial_iff (hz : z ∈ openBox)
    (hr : psiR Y =ᶠ[𝓝 z] fun _ => 0)
    (hw : L.Ω ∘ (Y z.1).P =ᶠ[𝓝 z.2] K.exceptional) :
    ForceFreeAt K F z ↔ HasDerivAt (radialBalance K Y L z.1) 0 z.2 := by
  have hs := K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2
  have hv : 0 < psiT Y z := (h.slices _ hz.1).pt_pos _ (Ioo_subset_Ioc_self hz.2)
  rw [h.force_free_iff hz, h.radial_stream hz hr hw, mul_eq_zero, or_iff_right hs.ne']
  have hd := h.balance_deriv hz
  dsimp only at hd
  constructor
  · intro he
    rwa [he, mul_zero] at hd
  intro hd'
  exact (mul_eq_zero.mp (hd.unique hd')).resolve_left (mul_pos zero_lt_two hv).ne'

theorem radial_invariant (hz : z ∈ openBox) (hr : psiR Y z = 0)
    (hw : L.Ω (psi Y z) = K.exceptional z.2) :
    K.delta (K.radius z.1) * s z.2 * fieldSquare (blMetric K z) (F z) / 2 =
      radialBalance K Y L z.1 z.2 := by
  have ht := Ioo_subset_Ioc_self hz.2
  have hx := K.radius_pos (Ioo_subset_Ioc_self hz.1)
  have he := K.field_invariant (K.radius_ext hz.1) ht (psiR Y z) (psiT Y z)
    (L.Ω (psi Y z)) (L.H (psi Y z))
  apply mul_left_cancel₀ (K.sigma_pos hx z.2).ne'
  rw [h.field_at hz, blMetric, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, he,
    hw, K.light_exceptional hx ht, Spin.gradientSq, hr]
  change _ = K.sigma _ _ * ((L.H (psi Y z))^2 - (psiT Y z)^2 / K.a^2)
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  field_simp
  ring

end EM.Represented
end Kerr
