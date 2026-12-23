import KerrExtraction.Ends

/-!
# Consequences for the two loads

The signed equations have no Ω term at the pole. Their continuous solution
on the closed interval is nevertheless unique for given end slopes. Nonzero
polar derivatives further force Ω(0) = Ω_H/2.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {q : Slopes} {Y : ℝ → Slice} {L M : Loads}

namespace SignedBoundary

theorem agrees (h : SignedBoundary K q L) :
    EqOn L.Ω (q.loads K).Ω positiveLabels ∧ EqOn L.H (q.loads K).H positiveLabels := by
  have hs : ∀ p ∈ positiveLabels, q.qo p + q.qi p ≠ 0 :=
    fun p hp => (add_pos (h.outer_pos p hp) (h.inner_pos p hp)).ne'
  exact ⟨fun p hp => (h.signed p hp).omega_eq hp.1.ne' (hs p hp),
    fun p hp => (h.signed p hp).current_eq (hs p hp)⟩

theorem unique_continuous (h : SignedBoundary K q L) (hc : L.ContinuousLoads)
    (g : SignedBoundary K q M) (gc : M.ContinuousLoads) :
    EqOn L.Ω M.Ω labels ∧ EqOn L.H M.H labels := by
  have e₁ := h.agrees.1.trans g.agrees.1.symm
  have e₂ := h.agrees.2.trans g.agrees.2.symm
  have ext {f₁ f₂ : ℝ → ℝ} (c₁ : ContinuousOn f₁ labels) (c₂ : ContinuousOn f₂ labels)
      (e : EqOn f₁ f₂ positiveLabels) : EqOn f₁ f₂ labels := by
    intro p hp
    rcases hp.1.eq_or_lt with he | hpos
    · subst p
      exact equal_at_axis c₁ c₂ e
    · exact e ⟨hpos, hp.2⟩
  exact ⟨ext hc.1 gc.1 e₁, ext hc.2 gc.2 e₂⟩

theorem continuous_reconstruction (h : SignedBoundary K q L) (hc : L.ContinuousLoads)
    (hq : q.Regular) : EqOn L.Ω (q.loads K).Ω labels ∧ EqOn L.H (q.loads K).H labels :=
  h.unique_continuous hc (hq.signed K) (q.loads_continuous hq K)

theorem axis_values (h : SignedBoundary K q L) (hc : L.ContinuousLoads) (hq : q.Regular)
    (ho : q.qo 0 = 1 / 2) (hi : q.qi 0 = 1 / 2) :
    L.Ω 0 = K.omegaH / 2 ∧ L.H 0 = 0 := by
  obtain ⟨hw, hh⟩ := h.continuous_reconstruction hc hq
  rw [hw zero_label, hh zero_label, Slopes.loads_zero]
  refine ⟨?_, rfl⟩
  simp only [Slopes.loads, ho, hi, omega, lam, Spin.omegaH]
  ring

theorem power_unique (h : SignedBoundary K q L) (g : SignedBoundary K q M) :
    EqOn L.power M.power labels := fun _ hp => (h.power_eq hp).trans (g.power_eq hp).symm

end SignedBoundary

theorem RegularEnds.axis (h : RegularEnds K Y L) (ho : 0 < (Y 0).pt 0) (hi : 0 < (Y 1).pt 0) :
    L.Ω 0 = K.omegaH / 2 ∧ L.H 0 = 0 ∧ HasDerivWithinAt L.power 0 labels 0 := by
  have hq := endSlopes_regular K (h.slices 0 zero_label) (h.slices 1 wall_mem) ho hi
  have he := h.signed.axis_values h.loads hq (Slice.q_axis _ _) (Slice.q_axis _ _)
  exact ⟨he.1, he.2, L.power_deriv_axis h.loads he.2⟩

end Kerr

