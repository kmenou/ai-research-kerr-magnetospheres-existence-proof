import KerrExtraction.Charts
import KerrExtraction.Axis
import KerrExtraction.Flux

/-!
# Traces of the electromagnetic field

A bounded x–t component in the regular chart implies the necessary signed
condition. Vanishing of x² A times this component suffices. These are
one-way implications, including at an extremal horizon.
-/

noncomputable section

open Filter Set Topology

namespace Kerr

theorem radial_neBot {z : ℝ} (hz : z ∈ labels) : (𝓝[interior] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, interior, closure_Ioo zero_ne_one]
  exact hz

def BoundedAtEnd (z : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in 𝓝[interior] z, |f x| ≤ C

theorem bounded_of_limit {z v : ℝ} {f : ℝ → ℝ} (hf : Tendsto f (𝓝[interior] z) (𝓝 v)) :
    BoundedAtEnd z f := by
  refine ⟨|v| + 1, ?_⟩
  exact (hf.abs.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => le_of_lt h)

namespace Spin

variable (K : Spin)

def NoPole (z : ℝ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun x => f x * (x^2 * K.A x)) (𝓝[interior] z) (𝓝 0)

theorem noPole_of_bounded {z : ℝ} {f : ℝ → ℝ} (hz : z = 0 ∨ z = 1)
    (hf : BoundedAtEnd z f) : K.NoPole z f := by
  obtain ⟨C, hc⟩ := hf
  apply bdd_le_mul_tendsto_zero' C hc
  have h : Continuous (fun x => x^2 * K.A x) := by unfold A; fun_prop
  have eq : z ^ 2 * K.A z = 0 := by rcases hz with rfl | rfl <;> simp
  exact eq ▸ h.continuousWithinAt (x := z)

/-- A path approaching either end need not be a field line. No radial derivative
limit and no rate of convergence of the angular derivative are required. -/
theorem residue_zero {z ε : ℝ} {t pr pt Ω H : ℝ → ℝ}
    (hz : z ∈ labels) (ht : ∀ x ∈ interior, t x ∈ positiveLabels)
    (htz : Tendsto t (𝓝[interior] z) (𝓝 (t z)))
    (hv : Tendsto pt (𝓝[interior] z) (𝓝 (pt z)))
    (hw : Tendsto Ω (𝓝[interior] z) (𝓝 (Ω z)))
    (hh : Tendsto H (𝓝[interior] z) (𝓝 (H z)))
    (hf : K.NoPole z (fun x => pull (K.jacobian ε x)
      (K.field (K.radius x) (t x) (pr x) (pt x) (Ω x) (H x)) 1 2)) :
    K.residue ε z (t z) (pt z) (Ω z) (H z) = 0 := by
  haveI := radial_neBot hz
  have hx : Tendsto (fun x => x) (𝓝[interior] z) (𝓝 z) := nhdsWithin_le_nhds
  have hs : Tendsto (fun x => s (t x)) (𝓝[interior] z) (𝓝 (s (t z))) :=
    htz.mul (tendsto_const_nhds.sub htz)
  have hB : Tendsto K.B (𝓝[interior] z) (𝓝 (K.B z)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hx.pow 2))
  have hZ : Tendsto (fun x => K.Z x (t x)) (𝓝[interior] z) (𝓝 (K.Z z (t z))) :=
    hB.sub ((tendsto_const_nhds.mul (hx.pow 2)).mul hs)
  have ha : Tendsto K.spinTerm (𝓝[interior] z) (𝓝 (K.spinTerm z)) :=
    tendsto_const_nhds.mul (hx.pow 2)
  have hr : Tendsto (fun x => -K.rPlus * K.residue ε x (t x) (pt x) (Ω x) (H x))
      (𝓝[interior] z) (𝓝 (-K.rPlus * K.residue ε z (t z) (pt z) (Ω z) (H z))) :=
    tendsto_const_nhds.mul ((hZ.mul hh).add
      (((tendsto_const_nhds.mul (ha.sub (hw.mul hB))).mul hs).mul hv))
  have hi : -K.rPlus * K.residue ε z (t z) (pt z) (Ω z) (H z) = 0 * s (t z) := by
    refine tendsto_nhds_unique_of_eventuallyEq hr ((show Tendsto _ _ _ from hf).mul hs) ?_
    filter_upwards [self_mem_nhdsWithin] with x hxi
    rw [mul_assoc _ (x^2 * K.A x), K.cleared hxi (ht x hxi)]
  rw [zero_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr K.rPlus_pos.ne')

end Spin

/-- Value of a compact chart component on a slice. No evaluation at the
endpoints is used as a proxy for taking a limit. -/
def Slice.chartXT (Y : Slice) (K : Spin) (L : Loads) (ε x t : ℝ) : ℝ :=
  pull (K.jacobian ε x) (Y.F K L (K.radius x) t) 1 2

theorem Slice.Regular.signed_of_residue {K : Spin} {Y : Slice} {p z ε Ω H : ℝ}
    (h : Y.Regular) (hp : p ∈ positiveLabels)
    (hr : K.residue ε z (Y.angle p) (Y.pt (Y.angle p)) Ω H = 0) :
    Y.q (K.betac z) p * H + p * (ε * (K.spinTerm z / K.B z - Ω)) = 0 := by
  rw [Y.q_of_pos _ hp, h.slope_formula _ hp, ← K.Z_div]
  have ht := h.angle_positive hp
  have hs := (s_pos ht).ne'
  have hv := (h.pt_pos _ ht).ne'
  have hb := (K.B_pos z).ne'
  unfold Spin.residue at hr
  field_simp
  linear_combination p * hr

end Kerr

