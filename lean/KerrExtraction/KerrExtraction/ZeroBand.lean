import KerrExtraction.Intervals

/-!
# Nearest zeros about a positive value

No differentiability of the continuous function or simplicity of either
root is needed. The component between these zeros is uniquely specified.
-/

noncomputable section

open Set

namespace Kerr

structure ZeroBand (f : ℝ → ℝ) (c u v : ℝ) : Prop where
  left_mem : u ∈ Ioo 0 c
  right_mem : v ∈ Ioo c 1
  left : f u = 0
  right : f v = 0
  pos : ∀ x ∈ Ioo u v, 0 < f x

variable {f : ℝ → ℝ} {c u v a b : ℝ}

theorem ZeroBand.unique (h : ZeroBand f c u v) (g : ZeroBand f c a b) :
    u = a ∧ v = b := by
  have ha := g.left_mem.2
  have hb := g.right_mem.1
  have hu := h.left_mem.2
  have hv := h.right_mem.1
  constructor
  · rcases lt_trichotomy u a with h₀ | he | h₁
    · exact False.elim ((h.pos a ⟨h₀, ha.trans hv⟩).ne' g.left)
    · exact he
    exact False.elim ((g.pos u ⟨h₁, hu.trans hb⟩).ne' h.left)
  · rcases lt_trichotomy v b with h₀ | he | h₁
    · exact False.elim ((g.pos v ⟨ha.trans hv, h₀⟩).ne' h.right)
    · exact he
    exact False.elim ((h.pos b ⟨hu.trans hb, h₁⟩).ne' g.right)

theorem zeroBand_exists (hc : c ∈ interior) (hf : ContinuousOn f labels)
    (h₀ : f 0 < 0) (h₁ : f 1 < 0) (hp : 0 < f c) :
    ∃ u v, ZeroBand f c u v := by
  have hl := hf.mono (Icc_subset_Icc_right hc.2.le)
  have hr := hf.mono (Icc_subset_Icc_left hc.1.le)
  have compact {d e : ℝ} (h : ContinuousOn f (Icc d e)) :
      IsCompact (Icc d e ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo hc.1.le hl (show (0:ℝ) ∈ Ioo _ _ from ⟨h₀,hp⟩)
  obtain ⟨y, hy, hye⟩ := intermediate_value_Ioo' hc.2.le hr (show (0:ℝ) ∈ Ioo _ _ from ⟨h₁,hp⟩)
  obtain ⟨u, ⟨hu, eu⟩, hmax⟩ := (compact hl).exists_isGreatest
    ⟨x, Ioo_subset_Icc_self hx, hxe⟩
  obtain ⟨v, ⟨hv, ev⟩, hmin⟩ := (compact hr).exists_isLeast
    ⟨y, Ioo_subset_Icc_self hy, hye⟩
  change f u = 0 at eu
  change f v = 0 at ev
  have hu₀ := hx.1.trans_le (hmax ⟨Ioo_subset_Icc_self hx, hxe⟩)
  have hv₁ := (hmin ⟨Ioo_subset_Icc_self hy, hye⟩).trans_lt hy.2
  have huc : u < c := hu.2.lt_of_ne fun e => hp.ne' (e ▸ eu)
  have hcv : c < v := hv.1.lt_of_ne fun e => hp.ne' (e.symm ▸ ev)
  refine ⟨u, v, ⟨hu₀,huc⟩, ⟨hcv,hv₁⟩, eu, ev, ?_⟩
  intro z hz
  by_contra! hbad
  rcases le_total z c with le | ge
  · have hs : Icc z c ⊆ Icc 0 c := Icc_subset_Icc_left (hu.1.trans hz.1.le)
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc le (hl.mono hs)
      (show (0:ℝ) ∈ Icc _ _ from ⟨hbad,hp.le⟩)
    exact (hz.1.trans_le hw.1).not_ge (hmax ⟨hs hw,he⟩)
  have hs : Icc c z ⊆ Icc c 1 := Icc_subset_Icc_right (hz.2.le.trans hv.2)
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' ge (hr.mono hs)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hbad,hp.le⟩)
  exact (hw.2.trans_lt hz.2).not_ge (hmin ⟨hs hw,he⟩)

end Kerr
