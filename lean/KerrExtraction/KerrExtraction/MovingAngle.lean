import KerrExtraction.Inverse
import KerrExtraction.Compact

/-!
# Moving angular inverses in the open exterior

Only the angular derivative and the derivative on fixed-angle rays are
input. The derivative along a label is obtained by a mean value argument.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

abbrev Point := ℝ × ℝ
abbrev openBox := interior ×ˢ interior

variable {K : Spin} {Y : ℝ → Slice} {x p t z : ℝ}

theorem Slice.Regular.angle_open {A : Slice} (h : A.Regular) (hp : p ∈ interior) :
    A.angle p ∈ interior := by
  have ht := h.angle_positive (Ioo_subset_Ioc_self hp)
  have hle := h.label_angle (Ioo_subset_Icc_self hp)
  refine ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩
  intro he
  rw [he, h.wall] at hle
  exact hp.2.ne' hle

theorem angle_limit_of_flux {f : Filter ℝ} (hm : (Y z).Regular)
    (hy : ∀ᶠ x in f, (Y x).Regular)
    (hf : ∀ t ∈ positiveLabels, Tendsto (fun x => (Y x).P t) f (𝓝 ((Y z).P t)))
    (hp : p ∈ positiveLabels) :
    Tendsto (fun x => (Y x).angle p) f (𝓝 ((Y z).angle p)) := by
  have hp' := Ioc_subset_Icc_self hp
  have ht := hm.angle_positive hp
  have ht' := hm.angle_mem hp'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h₀ : 0 < a
    · have h₁ : a ∈ positiveLabels := ⟨h₀, ha.le.trans ht.2⟩
      have h₂ := Ioc_subset_Icc_self h₁
      have hu := hm.strictMono h₂ ht' ha
      rw [hm.label_angle hp'] at hu
      filter_upwards [hy, (hf a h₁).eventually_lt_const hu] with x hx h
      apply (hx.strictMono.lt_iff_lt h₂ (hx.angle_mem hp')).mp
      rwa [hx.label_angle hp']
    · filter_upwards [hy] with x hx
      exact (le_of_not_gt h₀).trans_lt (hx.angle_positive hp).1
  · intro a ha
    by_cases h₁ : a ≤ 1
    · have h₀ : a ∈ positiveLabels := ⟨ht.1.trans ha, h₁⟩
      have h₂ := Ioc_subset_Icc_self h₀
      have hu := hm.strictMono ht' h₂ ha
      rw [hm.label_angle hp'] at hu
      filter_upwards [hy, (hf a h₀).eventually_const_lt hu] with x hx h
      apply (hx.strictMono.lt_iff_lt (hx.angle_mem hp') h₂).mp
      rwa [hx.label_angle hp']
    · filter_upwards [hy] with x hx
      exact (hx.angle_mem hp').2.trans_lt (lt_of_not_ge h₁)

theorem Slice.Regular.secant {A : Slice} (h : A.Regular) {a b : ℝ}
    (ha : a ∈ labels) (hb : b ∈ labels) :
    ∃ u ∈ uIcc a b, A.P b - A.P a = A.pt u * (b - a) := by
  have inc : ∀ c ∈ labels, ∀ d ∈ labels, c < d →
      ∃ u ∈ uIcc c d, A.P d - A.P c = A.pt u * (d - c) := by
    intro c hc d hd hcd
    have hs : Icc c d ⊆ labels := fun _ hu => ⟨hc.1.trans hu.1, hu.2.trans hd.2⟩
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope A.P A.pt hcd (h.continuous.mono hs)
      (fun _ ht => h.derivative ⟨hc.1.trans_lt ht.1, ht.2.trans_le hd.2⟩)
    rw [uIcc_of_le hcd.le]
    exact ⟨u, Ioo_subset_Icc_self hu, ((eq_div_iff (sub_pos.mpr hcd).ne').mp he).symm⟩
  rcases lt_trichotomy a b with hn | he | hn
  · exact inc a ha b hb hn
  · exact ⟨a, left_mem_uIcc, by simp [he]⟩
  · obtain ⟨u, hu, h'⟩ := inc b hb a ha hn
    rw [uIcc_comm]
    exact ⟨u, hu, by linear_combination -h'⟩

theorem secant_choice (Y : ℝ → Slice) (p a : ℝ) :
    ∃ c : ℝ → ℝ, (∀ y, c y ∈ uIcc a ((Y y).angle p)) ∧
      ∀ y, (Y y).Regular → p ∈ labels → a ∈ labels →
        p - (Y y).P a = (Y y).pt (c y) * ((Y y).angle p - a) := by
  have hc : ∀ y, ∃ u ∈ uIcc a ((Y y).angle p),
      (Y y).Regular → p ∈ labels → a ∈ labels →
        p - (Y y).P a = (Y y).pt u * ((Y y).angle p - a) := by
    intro y
    by_cases h : (Y y).Regular ∧ p ∈ labels ∧ a ∈ labels
    · obtain ⟨u, hu, eq⟩ := h.1.secant h.2.2 (h.1.angle_mem h.2.1)
      rw [h.1.label_angle h.2.1] at eq
      exact ⟨u, hu, fun _ _ _ => eq⟩
    exact ⟨a, left_mem_uIcc, fun hy hp ha => False.elim (h ⟨hy, hp, ha⟩)⟩
  choose c hmem he using hc
  exact ⟨c, hmem, he⟩

theorem moving_angle_deriv (hx : x ∈ interior) (hp : p ∈ interior)
    (hy : ∀ y ∈ interior, (Y y).Regular)
    (hP : ∀ t ∈ positiveLabels, ContinuousAt (fun y => (Y y).P t) x)
    (hpt : ContinuousAt (fun z : Point => (Y z.1).pt z.2) (x,(Y x).angle p))
    {r : ℝ} (hd : HasDerivAt (fun y => (Y y).P ((Y x).angle p)) r x) :
    HasDerivAt (fun y => (Y y).angle p) (-r / (Y x).pt ((Y x).angle p)) x := by
  let a := (Y x).angle p
  have he : interior ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hm := hy x hx
  have hp' := Ioo_subset_Icc_self hp
  have ha : a ∈ labels := hm.angle_mem hp'
  have hn : (Y x).pt a ≠ 0 := (hm.pt_pos _ (hm.angle_positive (Ioo_subset_Ioc_self hp))).ne'
  have ht : Tendsto (fun y => (Y y).angle p) (𝓝 x) (𝓝 a) :=
    angle_limit_of_flux hm (Eventually.mono he hy) (fun _ hu => hP _ hu)
      (Ioo_subset_Ioc_self hp)
  obtain ⟨c, hmem, hc⟩ := secant_choice Y p a
  have hl : Tendsto c (𝓝 x) (𝓝 a) := by
    have hl := (tendsto_const_nhds (x := a)).min ht
    have hu := (tendsto_const_nhds (x := a)).max ht
    rw [min_self] at hl
    rw [max_self] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun y => (hmem y).1) (fun y => (hmem y).2)
  have hv : Tendsto (fun y => (Y y).pt (c y)) (𝓝[≠] x) (𝓝 ((Y x).pt a)) :=
    (hpt.tendsto.comp (tendsto_id.prodMk_nhds hl)).mono_left nhdsWithin_le_nhds
  have hd' := hasDerivAt_iff_tendsto_slope.mp (hd.const_sub p)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hd'.div hv hn).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, hv.eventually_ne hn] with y hy' hv'
  simp only [Pi.div_apply, slope_def_field, hm.label_angle hp', sub_self, sub_zero]
  rw [hc y (hy y hy') hp' ha, div_right_comm, mul_div_cancel_left₀ _ hv']
 
end Kerr

