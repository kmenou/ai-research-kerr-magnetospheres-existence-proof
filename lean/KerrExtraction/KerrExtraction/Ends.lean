import KerrExtraction.Trace

/-!
# Deriving the two signed laws

The angular traces are defined at x = 0 and x = 1. For the first formulation,
the limits are taken on rays of fixed polar angle. The second formulation
takes limits at fixed positive flux and does not require continuity of the loads.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

/-- The end slopes are derived from inverse angular flux maps. -/
def endSlopes (K : Spin) (Y : ℝ → Slice) : Slopes :=
  ⟨(Y 0).q (K.betac 0), (Y 1).q (K.betac 1)⟩

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {ε z p : ℝ}

theorem endSlopes_regular (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (hpo : 0 < (Y 0).pt 0) (hpi : 0 < (Y 1).pt 0) :
    (endSlopes K Y).Regular :=
  ⟨ho.q_continuous _ hpo, hi.q_continuous _ hpi,
    fun _ hp => ho.q_pos (K.betac_nonneg _) (K.betac_lt_one _) hp,
    fun _ hp => hi.q_pos (K.betac_nonneg _) (K.betac_lt_one _) hp⟩

/-- Compatibility of the end value of the field with the null chart. -/
def TraceLaw (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε z : ℝ) : Prop :=
  ∀ p ∈ positiveLabels, K.residue ε z ((Y z).angle p) ((Y z).pt ((Y z).angle p))
    (L.Ω p) (L.H p) = 0

theorem signed_of_traces (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (h₀ : TraceLaw K Y L (-1) 0) (h₁ : TraceLaw K Y L 1 1) :
    SignedBoundary K (endSlopes K Y) L := by
  refine ⟨fun _ hp => ho.q_pos (K.betac_nonneg _) (K.betac_lt_one _) (Ioc_subset_Icc_self hp),
    fun _ hp => hi.q_pos (K.betac_nonneg _) (K.betac_lt_one _) (Ioc_subset_Icc_self hp), ?_⟩
  intro p hp
  constructor
  · have he := ho.signed_of_residue hp (h₀ p hp)
    simpa only [endSlopes, Spin.spinTerm_zero, zero_div, zero_sub, neg_one_mul, neg_neg] using he
  · have he := hi.signed_of_residue hp (h₁ p hp)
    rw [Spin.spinTerm_one, mul_div_cancel_right₀ _ (K.B_pos 1).ne', one_mul] at he
    exact he

/-- Fixed-angle limits are only imposed away from the axis. -/
structure RayEnd (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε z : ℝ) : Prop where
  flux : ∀ t ∈ positiveLabels, Tendsto (fun x => (Y x).P t) (𝓝[interior] z) (𝓝 ((Y z).P t))
  angular : ∀ t ∈ positiveLabels,
    Tendsto (fun x => (Y x).pt t) (𝓝[interior] z) (𝓝 ((Y z).pt t))
  bounded : ∀ t ∈ positiveLabels,
    BoundedAtEnd z (fun x => (Y x).chartXT K L ε x t)

/-- The hypotheses are angular regularity, common continuous loads, and the
specified regular charts at the radial ends. There is no signed law in them. -/
structure RegularEnds (K : Spin) (Y : ℝ → Slice) (L : Loads) : Prop where
  slices : ∀ x ∈ labels, (Y x).Regular
  loads : L.ContinuousLoads
  infinity : RayEnd K Y L (-1) 0
  horizon : RayEnd K Y L 1 1

theorem RayEnd.trace_positive (h : RayEnd K Y L ε z) (hz : z = 0 ∨ z = 1)
    (hy : ∀ x ∈ labels, (Y x).Regular) (hc : ContinuousOn L.Ω positiveLabels ∧
      ContinuousOn L.H positiveLabels) :
    TraceLaw K Y L ε z := by
  have hm : z ∈ labels := hz.elim (fun he => he.symm ▸ zero_label)
    (fun he => he.symm ▸ wall_mem)
  intro p hp
  let t := (Y z).angle p
  have ht : t ∈ positiveLabels := (hy z hm).angle_positive hp
  have hs : Tendsto (fun x => (Y x).P t) (𝓝[interior] z) (𝓝[positiveLabels] ((Y z).P t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.flux t ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hy x (Ioo_subset_Icc_self hx)).positive ht
  have hlabel := (hy z hm).positive ht
  have he := K.residue_zero (t := fun _ => t) (pr := fun x => (Y x).pr t)
    (ε := ε) hm (fun _ _ => ht) tendsto_const_nhds (h.angular t ht)
    ((hc.1 _ hlabel).tendsto.comp hs) ((hc.2 _ hlabel).tendsto.comp hs)
    (K.noPole_of_bounded hz (h.bounded t ht))
  simp only [Function.comp_apply, t, (hy z hm).label_angle (Ioc_subset_Icc_self hp)] at he
  exact he

theorem RayEnd.trace (h : RayEnd K Y L ε z) (hz : z = 0 ∨ z = 1)
    (hy : ∀ x ∈ labels, (Y x).Regular) (hc : L.ContinuousLoads) :
    TraceLaw K Y L ε z :=
  h.trace_positive hz hy ⟨hc.1.mono Ioc_subset_Icc_self, hc.2.mono Ioc_subset_Icc_self⟩

theorem RegularEnds.signed (h : RegularEnds K Y L) : SignedBoundary K (endSlopes K Y) L :=
  signed_of_traces (h.slices 0 zero_label) (h.slices 1 wall_mem)
    (h.infinity.trace (Or.inl rfl) h.slices h.loads)
    (h.horizon.trace (Or.inr rfl) h.slices h.loads)

/-- An alternative test along a prescribed label. Only subleading behavior
relative to the largest coordinate pole is required of the chart component. -/
structure LineEnd (K : Spin) (Y : ℝ → Slice) (L : Loads) (ε z : ℝ) : Prop where
  angle : ∀ p ∈ positiveLabels, Tendsto (fun x => (Y x).angle p) (𝓝[interior] z)
    (𝓝 ((Y z).angle p))
  angular : ∀ p ∈ positiveLabels, Tendsto (fun x => (Y x).pt ((Y x).angle p))
    (𝓝[interior] z) (𝓝 ((Y z).pt ((Y z).angle p)))
  small : ∀ p ∈ positiveLabels,
    K.NoPole z (fun x => (Y x).chartXT K L ε x ((Y x).angle p))

theorem LineEnd.trace (h : LineEnd K Y L ε z) (hz : z ∈ labels)
    (hy : ∀ x ∈ interior, (Y x).Regular) : TraceLaw K Y L ε z := by
  intro p hp
  apply K.residue_zero (ε := ε) (pr := fun x => (Y x).pr ((Y x).angle p))
    (Ω := fun _ => L.Ω p) (H := fun _ => L.H p) hz
    (fun x hx => (hy x hx).angle_positive hp) (h.angle p hp)
    (h.angular p hp) tendsto_const_nhds tendsto_const_nhds
  apply (show Tendsto _ _ _ from h.small p hp).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Slice.chartXT, Slice.F, (hy x hx).label_angle (Ioc_subset_Icc_self hp)]

theorem signed_of_lines (hy : ∀ x ∈ labels, (Y x).Regular)
    (h₀ : LineEnd K Y L (-1) 0) (h₁ : LineEnd K Y L 1 1) :
    SignedBoundary K (endSlopes K Y) L := by
  have hs := fun x hx => hy x (Ioo_subset_Icc_self hx)
  exact signed_of_traces (hy 0 zero_label) (hy 1 wall_mem)
    (h₀.trace zero_label hs) (h₁.trace wall_mem hs)

end Kerr

