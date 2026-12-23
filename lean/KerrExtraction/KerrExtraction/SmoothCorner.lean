import KerrExtraction.FinitePole
import KerrExtraction.Differential

/-!
# Joint smoothness at the extremal horizon-axis corner

Joint derivatives here are real Fréchet derivatives within an actual closed
rectangle in (x,t). One-sided radial and angular derivatives on its boundary
are obtained by restricting these derivatives to segments.
-/

noncomputable section

open Set Filter Topology ContDiff

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {n : ℕ} {r b v c w j : ℝ}

def cornerBox (r b : ℝ) := Icc r 1 ×ˢ Icc (0:ℝ) b

theorem corner_traces (hr : r < 1) (hb : b ∈ positiveLabels) (hi : (Y 1).Regular)
    (hf : ContDiffOn ℝ ((n+1:ℕ):WithTop ℕ∞) (psi Y) (cornerBox r b)) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (Y 1).pt (Icc 0 b) ∧
    ContDiffOn ℝ (n:WithTop ℕ∞) (horizonFluxDerivative Y) (Icc 0 b) := by
  have hs : MapsTo (fun t => ((1:ℝ),t)) (Icc 0 b) (cornerBox r b) :=
    fun _ ht => ⟨⟨hr.le,le_rfl⟩,ht⟩
  have ht : Icc (0:ℝ) b ⊆ labels := Icc_subset_Icc_right hb.2
  have hline : ∀ k : WithTop ℕ∞, ContDiffOn ℝ k (fun t : ℝ => ((1:ℝ),t)) (Icc 0 b) :=
    fun _ => contDiffOn_const.prodMk contDiffOn_id
  have hu := uniqueDiffOn_Icc hb.1
  have hh : (n:WithTop ℕ∞) + 1 ≤ ((n+1:ℕ):WithTop ℕ∞) := by simp
  constructor
  · have he : ContDiffOn ℝ ((n+1:ℕ):WithTop ℕ∞) (Y 1).P (Icc 0 b) := hf.comp (hline _) hs
    apply (he.derivWithin hu hh).congr
    intro t h
    exact ((hi.angular _ (ht h)).mono ht |>.derivWithin (hu _ h)).symm
  have hd := hf.fderivWithin ((uniqueDiffOn_Icc hr).prod hu) hh
  apply ((hd.comp (hline _) hs).clm_apply (contDiffOn_const (c := ((1:ℝ),(0:ℝ))))).congr
  intro t h
  have hder := hf.differentiableOn (by simp) _ (hs h)
  have hc := hder.hasFDerivWithinAt.comp_hasDerivWithinAt 1
    (f := fun x : ℝ => (x,t)) (((hasDerivAt_id' (1:ℝ)).prodMk
      (hasDerivAt_const (1:ℝ) t)).hasDerivWithinAt (s := Icc r 1))
    (fun _ hx => ⟨hx,h⟩)
  have hw : Icc r (1:ℝ) ∈ 𝓝[labels] 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hr)] with y hy hy'
    exact ⟨le_of_lt hy',hy.2⟩
  exact (hc.mono_of_mem_nhdsWithin hw).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)

theorem exists_pole_index (hv : 0 < v) : ∃ n : ℕ, 1 < 2 * (n+1:ℝ) * v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/v)
  exact ⟨n, (div_lt_iff₀ hv).mp (hn.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

namespace EM.Magnetosphere

variable (h : Magnetosphere K Y F)
include h

theorem no_order_box (ha : K.a = 1) (hc : Bands K F 1 1)
    (he : Coeff (Y 1).pt n c) (hp : 0 < c) (hr : r < 1) (hb : b ∈ positiveLabels) :
    ¬ ContDiffOn ℝ ((n+2:ℕ):WithTop ℕ∞) (psi Y) (cornerBox r b) := by
  intro hf
  exact h.order_obstruction ha hc he hp hb.1
    (corner_traces (n := n+1) hr hb h.horizon.regular hf).2

theorem no_finite_box (ha : K.a = 1) (hc : Bands K F 1 1)
    (hv : Tendsto (endSlopes K Y).qi (𝓝[positiveLabels] 0) (𝓝 v)) (hn : 1 < 2 * (n+1:ℝ)*v)
    (hr : r < 1) (hb : b ∈ positiveLabels) :
    ¬ ContDiffOn ℝ ((n+2:ℕ):WithTop ℕ∞) (psi Y) (cornerBox r b) := by
  intro hf
  have ht := (corner_traces (n := n+1) hr hb h.horizon.regular hf).1
  obtain ⟨m,hm,c,hc',he⟩ := h.horizon.regular.pole_order (K.betac_nonneg 1) hv hn hb.1
    (ht.of_le (Nat.cast_le.mpr (Nat.le_succ _)))
  exact h.no_order_box ha hc he hc' hr hb (hf.of_le (Nat.cast_le.mpr (Nat.add_le_add_right hm 2)))

theorem no_smooth_box (ha : K.a = 1) (hc : Bands K F 1 1)
    (hl : PolarLoads (loads K Y F) w j) (hr : r < 1) (hb : b ∈ positiveLabels) :
    ¬ ContDiffOn ℝ ∞ (psi Y) (cornerBox r b) := by
  have ho := h.infinity.regular
  have hi := h.horizon.regular
  obtain ⟨_,hw,hj⟩ := h.signed.polar_strict ho hi hl
  have hv := (h.signed.polar_slopes ho hi hl).2
  obtain ⟨n,hn⟩ := exists_pole_index (div_pos (sub_pos.mpr hw) (K.omegaH_pos.trans_le hj))
  intro hf
  exact h.no_finite_box ha hc hv hn hr hb (hf.of_le (WithTop.coe_le_coe.mpr le_top))

end EM.Magnetosphere
end Kerr

