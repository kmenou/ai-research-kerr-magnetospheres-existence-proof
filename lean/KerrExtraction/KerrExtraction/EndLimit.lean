import KerrExtraction.MassLimit
import KerrExtraction.Nonextinction

/-!
# Luminosity saturation from end data

Pointwise convergence of both slopes already yields a lower bound.
Convergence of the angular square moment at either one of the two ends
also rules out extra energy in shrinking sets of labels.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {x p : ℝ}

namespace EndFlow

variable (h : EndFlow K Y L)
include h

theorem regular_of_end (hx : x=0 ∨ x=1) : (Y x).Regular := by
  rcases hx with rfl|rfl
  · exact h.outer
  exact h.inner

theorem energy_le_weight (hx : x=0 ∨ x=1) (hp : p ∈ positiveLabels) :
    0 ≤ L.energy p ∧ L.energy p ≤ Real.pi/2 * weight K Y x p := by
  refine ⟨(h.signed.energy_pos hp).le,?_⟩
  have h₁ := h.speed_bounds hp
  have hm := (weight_pos K (h.regular_of_end hx) hp).le
  have hf : flow K L p ≤ weight K Y x p := by
    rcases hx with rfl|rfl
    · rw [h.outer_flow hp]
      exact mul_le_of_le_one_right hm h₁.2.le
    rw [h.inner_flow hp]
    exact mul_le_of_le_one_right hm (sub_le_self _ h₁.1.le)
  have hw : work K L p ≤ weight K Y x p :=
    (mul_le_of_le_one_left (h.flow_pos hp).le h₁.2.le).trans hf
  have hb : 2 * Real.pi * K.omegaH^2 ≤ Real.pi/2 := by
    rw [show 2 * Real.pi * K.omegaH^2 = Real.pi/2 * K.b by
      unfold Spin.omegaH Spin.b; ring]
    exact mul_le_of_le_one_right (half_pos Real.pi_pos).le K.b_le_one
  rw [energy_work]
  exact mul_le_mul hb hw (mul_pos h₁.1 (h.flow_pos hp)).le (half_pos Real.pi_pos).le

end EndFlow

variable {ι : Type*} {l : Filter ι} {k : ι → Spin} {y : ι → ℝ → Slice} {m : ι → Loads}

/-- Only the two logarithmic slope profiles need to converge. -/
def SlopesTo (l : Filter ι) (k : ι → Spin) (y : ι → ℝ → Slice) (K : Spin)
    (Y : ℝ → Slice) : Prop :=
  ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ p ∈ positiveLabels,
    Tendsto (fun i => qLine (k i) (y i) p x) l (𝓝 (qLine K Y p x))

variable (h : ∀ i, EndFlow (k i) (y i) (m i)) (ht : EndFlow K Y L)
  (hs : SlopesTo l k y K Y)

include h ht hs

theorem energy_limit (hb : Tendsto (fun i => (k i).b) l (𝓝 K.b)) (hp : p ∈ positiveLabels) :
    Tendsto (fun i => (m i).energy p) l (𝓝 (L.energy p)) := by
  have ho := hs 0 (Or.inl rfl) p hp
  have hi := hs 1 (Or.inr rfl) p hp
  have hd : 0 < qLine K Y p 0 + qLine K Y p 1 :=
    add_pos (ht.signed.outer_pos p hp) (ht.signed.inner_pos p hp)
  have hl := (((hb.const_mul Real.pi).mul_const p).mul ho).div
    (((ho.add hi).pow 2).const_mul 2) (by positivity)
  rw [ht.signed.energy_eq hp]
  exact hl.congr fun i => ((h i).signed.energy_eq hp).symm

theorem weight_limit (hx : x=0 ∨ x=1) (hp : p ∈ positiveLabels) :
    Tendsto (fun i => weight (k i) (y i) x p) l (𝓝 (weight K Y x p)) := by
  have hv := ht.regular_of_end hx
  have hn : qLine K Y p x ≠ 0 :=
    (hv.q_pos (K.betac_nonneg _) (K.betac_lt_one _) (Ioc_subset_Icc_self hp)).ne'
  have he : p / qLine K Y p x = weight K Y x p :=
    (div_eq_iff hn).mpr (weight_q K hv hp).symm
  rw [← he]
  apply ((tendsto_const_nhds (x := p)).div (hs x hx p hp) hn).congr
  intro i
  have hu := (h i).regular_of_end hx
  exact (div_eq_iff (hu.q_pos ((k i).betac_nonneg x) ((k i).betac_lt_one x)
    (Ioc_subset_Icc_self hp)).ne').mpr (weight_q (k i) hu hp).symm

variable [l.IsCountablyGenerated]

theorem power_liminf (hb : Tendsto (fun i => (k i).b) l (𝓝 K.b))
    {P : ℝ} (hP : P < L.powerN) : ∀ᶠ i in l, P < (m i).powerN :=
  total.eventually_above (fun i => (h i).energy) ht.energy
    (fun i _ hp => ((h i).signed.energy_pos hp).le) (fun _ hp => (ht.signed.energy_pos hp).le)
    (fun _ hp => energy_limit h ht hs hb hp) hP

theorem power_limit (hb : Tendsto (fun i => (k i).b) l (𝓝 K.b))
    (hx : x=0 ∨ x=1) (hm : Tendsto (fun i => moment (k i) (y i) x) l (𝓝 (moment K Y x))) :
    Tendsto (fun i => (m i).powerN) l (𝓝 L.powerN) := by
  let G := fun i p => Real.pi/2 * weight (k i) (y i) x p
  let g := fun p => Real.pi/2 * weight K Y x p
  have hc : ∀ i, ContinuousOn (G i) labels := fun i =>
    continuousOn_const.mul (weight_continuous (k i) ((h i).regular_of_end hx))
  have hd : ContinuousOn g labels :=
    continuousOn_const.mul (weight_continuous K (ht.regular_of_end hx))
  refine total.varying (fun i => (h i).energy) ht.energy hc hd
    (fun i _ hp => (h i).energy_le_weight hx hp) (fun _ hp => ht.energy_le_weight hx hp)
    (fun _ hp => energy_limit h ht hs hb hp)
    (fun _ hp => (weight_limit h ht hs hx hp).const_mul _) ?_
  simp only [G,g,total.scale]
  exact hm.const_mul _

theorem strong_limit (hb : Tendsto (fun i => (k i).b) l (𝓝 K.b))
    (hx : x=0 ∨ x=1) (hm : Tendsto (fun i => moment (k i) (y i) x) l (𝓝 (moment K Y x))) :
    Tendsto (fun i => (m i).powerN) l (𝓝 L.powerN) ∧
    Tendsto (fun i => total (fun p => |(m i).energy p - L.energy p|)) l (𝓝 0) ∧
    TendstoUniformlyOn (fun i => (m i).power) L.power l labels := by
  have hl := power_limit h ht hs hb hx hm
  have ha := total.absolute (fun i => (h i).energy) ht.energy
    (fun i _ hp => ((h i).signed.energy_pos hp).le) (fun _ hp => (ht.signed.energy_pos hp).le)
    (fun _ hp => energy_limit h ht hs hb hp) hl
  exact ⟨hl,ha,total.caps_uniform (fun i => (h i).energy) ht.energy ha⟩

end Kerr

