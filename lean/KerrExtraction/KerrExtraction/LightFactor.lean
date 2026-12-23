import KerrExtraction.Magnetic
import KerrExtraction.Radial

/-!
# The compactified light factor

Use the continuous polynomial form at both radial ends. Positivity is
preserved in the exterior. The sign is strict at the corotation radius.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

namespace Spin

variable (K : Spin) {x t Ω : ℝ}

def lightC (x t Ω : ℝ) :=
  x^2 * K.A x * (1 - K.a * Ω * s t)^2 -
    K.rPlus^2 * s t * (K.spinTerm x - K.B x * Ω)^2

theorem lightC_eq (hx : x ∈ interior) (t Ω : ℝ) :
    K.lightC x t Ω = x^2 * K.Z x t * K.light (K.radius x) t Ω := by
  have hp := K.radius_pos (Ioo_subset_Ioc_self hx)
  have hn := hp.ne'
  have hz := (K.Z_pos x t).ne'
  have hr : K.radius x ^ 2 * x^2 = K.rPlus^2 := by
    rw [radius, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx.1.ne')]
  rw [light_formula _ hp, K.scale_delta hx.1, K.scale_sigma hx.1, K.scale_R hx.1,
    show K.a - K.radius x^2 * K.B x * Ω =
      K.radius x^2 * (K.spinTerm x - K.B x * Ω) by
        rw [mul_sub, ← K.scale_spin hx.1, mul_assoc]]
  unfold lightC
  rw [← hr]
  field_simp

theorem lightC_outer (ht : t ∈ positiveLabels) (hΩ : 0 < Ω) : K.lightC 0 t Ω < 0 := by
  have hs := s_pos ht
  have hr := K.rPlus_pos
  simp only [lightC, spinTerm_zero, B_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, one_mul, zero_sub, neg_sq, neg_lt_zero]
  positivity

theorem lightC_inner (ht : t ∈ positiveLabels) (hΩ : Ω < K.omegaH) : K.lightC 1 t Ω < 0 := by
  have hs := s_pos ht
  have hr := K.rPlus_pos
  have hB := K.B_pos 1
  rw [lightC, A_one, mul_zero, zero_mul, zero_sub, neg_lt_zero, spinTerm_one,
    mul_comm K.omegaH, ← mul_sub]
  exact mul_pos (mul_pos (sq_pos_of_pos hr) hs)
    (sq_pos_of_pos (mul_pos hB (sub_pos.mpr hΩ)))

theorem lightC_corotation (hx : x ∈ interior) (hΩ : 0 < Ω) (hh : Ω < K.omegaH)
    (hr : K.radialRate x = Ω) (t : ℝ) : 0 < K.lightC x t Ω := by
  have hB := K.B_pos x
  have hc := (div_eq_iff hB.ne').mp hr
  have hω : Ω < 1 := by unfold omegaH at hh; linarith [K.d_le_one]
  have hao := mul_le_of_le_one_left hΩ.le K.le_one
  have he := mul_le_of_le_one_right (mul_pos K.pos hΩ).le (s_le_one t)
  rw [lightC, hc, mul_comm Ω (K.B x), sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero]
  exact mul_pos (mul_pos (sq_pos_of_pos hx.1) (K.A_pos hx))
    (sq_pos_of_pos (sub_pos.mpr (he.trans_lt (hao.trans_lt hω))))

theorem radialRate_strict : StrictMonoOn K.radialRate labels := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (K.radialRate_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(K.radialRate_deriv x).deriv]
  have ha := K.omegaH_pos
  have hb := K.b_pos
  have hB := K.B_pos x
  have hx' := hx.1
  positivity

theorem unique_corotation (hΩ : 0 < Ω) (hh : Ω < K.omegaH) :
    ∃! x, x ∈ interior ∧ K.radialRate x = Ω := by
  have he := intermediate_value_Ioo zero_le_one (show ContinuousOn K.radialRate labels from
    fun x _ => (K.radialRate_deriv x).continuousAt.continuousWithinAt)
  rw [radialRate_zero, radialRate_one] at he
  obtain ⟨x, hx, hr⟩ := he (show Ω ∈ Ioo (0:ℝ) K.omegaH from ⟨hΩ,hh⟩)
  exact ⟨x, ⟨hx,hr⟩, fun _ hu => K.radialRate_strict.injOn (Ioo_subset_Icc_self hu.1)
    (Ioo_subset_Icc_self hx) (hu.2.trans hr.symm)⟩

end Spin

theorem EM.Magnetosphere.angle_continuous {K : Spin} {Y : ℝ → Slice} {F : Tensor}
    (h : EM.Magnetosphere K Y F) {p : ℝ} (hp : p ∈ positiveLabels) :
    ContinuousOn (fun x => (Y x).angle p) labels := by
  intro x hx
  have ht : ∀ t ∈ positiveLabels, ContinuousWithinAt (fun z => (Y z).P t) interior x := by
    intro t hu
    rcases hx.1.eq_or_lt with he | h₀
    · subst x
      exact h.infinity.flux _ hu
    rcases hx.2.eq_or_lt with he | h₁
    · subst x
      exact h.horizon.flux _ hu
    exact (h.chart.continuous_ray ⟨h₀,h₁⟩ hu).continuousWithinAt
  have hr : ∀ᶠ z in 𝓝[interior] x, (Y z).Regular :=
    Eventually.mono self_mem_nhdsWithin h.slices
  have ha : ContinuousWithinAt (fun z => (Y z).angle p) interior x :=
    angle_limit_of_flux (h.all_slices _ hx) hr ht hp
  have hi : labels = insert 0 (insert 1 interior) := by
    ext y
    simp only [labels, interior, mem_insert_iff, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨a,b⟩
      rcases a.eq_or_lt with e | h₀
      · exact Or.inl e.symm
      exact Or.inr (b.eq_or_lt.imp_right fun hu => ⟨h₀,hu⟩)
    · rintro (rfl|rfl|⟨a,b⟩)
      · exact zero_label
      · exact wall_mem
      exact ⟨a.le, b.le⟩
  rwa [hi, continuousWithinAt_insert, continuousWithinAt_insert]

end Kerr
