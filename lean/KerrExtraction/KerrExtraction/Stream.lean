import KerrExtraction.StreamFlux
import KerrExtraction.Closure

/-!
# Exact equivalence to the stream equation

The full force covector is a scalar multiple of dP. The proof never divides
by the light factor. Thus the same equation is necessary at a light surface.
-/

noncomputable section

open Set Matrix

namespace Kerr.EM

theorem force_algebra (J : Index → ℝ) (pr pt Ω H dH σ C : ℝ)
    (hn : C ≠ 0) (h1 : J 1 = dH * pt) (h2 : J 2 = -(dH * pr)) (i : Index) :
    C * (∑ j, form pr pt Ω (σ*H/C) i j * J j) =
      -![0,pr,pt,0] i * (C * (Ω * J 0 - J 3) + σ*H*dH) := by
  fin_cases i <;> simp [form_entries, Fin.sum_univ_four, h1, h2, hn] <;> field_simp <;> ring

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {F : Tensor} {z : Point}

namespace Represented

variable (h : Represented K Y F L)
include h

theorem force_identity (hz : z ∈ openBox) (i : Index) :
    K.delta (K.radius z.1) * s z.2 * (∑ j, F z i j * current K F z j) =
      -![0,psiR Y z,psiT Y z,0] i * stream K Y L z := by
  have hc := (mul_pos (K.delta_pos (K.radius_ext hz.1)) (s_pos
    (Ioo_subset_Ioc_self hz.2))).ne'
  obtain ⟨hr,ht⟩ := h.current_orbit hz
  rw [(h.current_derivs hz).2] at hr
  rw [(h.current_derivs hz).1] at ht
  rw [h.field_at hz, Spin.field, h.stream_current hz]
  exact force_algebra _ _ _ _ _ _ _ _ hc hr ht i

theorem force_free_iff (hz : z ∈ openBox) :
    ForceFreeAt K F z ↔ stream K Y L z = 0 := by
  constructor
  · intro hf
    have he := h.force_identity hz 2
    have hv : psiT Y z ≠ 0 := ((h.slices _ hz.1).pt_pos _ (Ioo_subset_Ioc_self hz.2)).ne'
    rw [hf, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hv)
  · intro hs i
    have he := h.force_identity hz i
    rw [hs, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_pos (K.delta_pos (K.radius_ext hz.1)) (s_pos (Ioo_subset_Ioc_self hz.2))).ne'

theorem solution_iff :
    Solution K Y F ↔ ∀ z ∈ openBox, stream K Y L z = 0 := by
  constructor
  · exact fun hf z hz => (h.force_free_iff hz).mp (hf.force_free z hz)
  · exact fun hs => ⟨h.toFieldData, fun _ hz => h.closed hz,
      fun z hz => (h.force_free_iff hz).mpr (hs z hz)⟩

end Represented

theorem Solution.stream_zero (h : Solution K Y F) (hz : z ∈ openBox) :
    stream K Y (loads K Y F) z = 0 :=
  h.represented.solution_iff.mp h z hz

/-- A characterization before imposing the two radial end conditions. -/
theorem solution_iff_stream :
    Solution K Y F ↔ ∃ L, Represented K Y F L ∧ ∀ z ∈ openBox, stream K Y L z = 0 := by
  constructor
  · exact fun h => ⟨loads K Y F, h.represented, fun _ hz => h.stream_zero hz⟩
  · rintro ⟨_,h,hs⟩
    exact h.solution_iff.mpr hs

end Kerr.EM
