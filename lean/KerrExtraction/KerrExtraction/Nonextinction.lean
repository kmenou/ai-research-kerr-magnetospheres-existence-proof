import KerrExtraction.TraceBounds

/-!
# Fixed-flux power near extremality

Only the compactified end distributions enter. There is no assumption
that the angular velocities have a limit as the spin tends to one.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

/-- Maximum of the two angular square integrals. -/
def concentration (Y : ℝ → Slice) := max (squareMass (Y 0)) (squareMass (Y 1))

/-- Explicit lower bound on power divided by b for a square-integral cap B. -/
def floorPower (B : ℝ) := Real.pi / (32 * B * Real.log (8*B)^2)

theorem floor_pos {B : ℝ} (hb : 1 ≤ B) : 0 < floorPower B := by
  have h := Real.log_pos (show 1 < 8*B by linarith)
  have hπ := Real.pi_pos
  have hb' := zero_lt_one.trans_le hb
  unfold floorPower
  positivity

theorem floor_eq (B : ℝ) : floorPower B = Real.pi / 2 * lowerE B (1/2) := by
  unfold lowerE commonLength floorPower
  rw [show ((1:ℝ)/2)^2 / (2*B) = (8*B)⁻¹ by ring, Real.log_inv, neg_neg]
  ring

theorem power_b (K : Spin) (L : Loads) :
    L.powerN = Real.pi / 2 * K.b * E K L := by
  rw [power_E K L, Spin.omegaH, Spin.b]
  ring

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {B x : ℝ}

theorem EndFlow.power_bounds (h : EndFlow K Y L) (hb : concentration Y ≤ B) :
    0 < floorPower B ∧ K.b * floorPower B ≤ L.powerN ∧
    L.powerN ≤ Real.pi * K.b * B / 4 := by
  obtain ⟨ho, hi⟩ := max_le_iff.mp hb
  have ht := h.uniform_bounds (show (1:ℝ)/2 ∈ interior from ⟨by norm_num, by norm_num⟩) ho hi
  have hc := mul_pos (half_pos Real.pi_pos) K.b_pos
  rw [power_b K L]
  refine ⟨floor_pos (h.outer.one_le_squareMass.trans ho), ?_, ?_⟩
  · rw [floor_eq, ← mul_assoc, mul_comm K.b]
    exact mul_le_mul_of_nonneg_left ht.2.1 hc.le
  · exact (mul_le_mul_of_nonneg_left ht.2.2 hc.le).trans_eq (by ring)

theorem EM.Magnetosphere.power_bounds {F : Tensor} (h : EM.Magnetosphere K Y F)
    (hx : x ∈ interior) (hb : concentration Y ≤ B) :
    0 < floorPower B ∧ K.b * floorPower B ≤ EM.surface K F x 0 1 ∧
    EM.surface K F x 0 1 ≤ Real.pi * K.b * B / 4 := by
  rw [h.total_eq hx]
  exact h.endFlow.power_bounds hb

theorem EM.Magnetosphere.peak {F : Tensor} (h : EM.Magnetosphere K Y F)
    (hx : x ∈ interior) :
    EM.surface K F x 0 1 ≤ Real.pi * K.b * moment K Y 1 / 8 ∧
    (EM.surface K F x 0 1 = Real.pi * K.b * moment K Y 1 / 8 ↔
      ∀ p ∈ positiveLabels, (endSlopes K Y).qo p = (endSlopes K Y).qi p) := by
  have hpos := mul_pos (half_pos Real.pi_pos) K.b_pos
  rw [h.total_eq hx, power_b K, show Real.pi * K.b * moment K Y 1 / 8 =
      Real.pi / 2 * K.b * (moment K Y 1 / 4) by ring,
    mul_le_mul_iff_right₀ hpos, mul_right_inj' hpos.ne']
  exact h.endFlow.at_half_speed.2

variable {ι : Type*} {l : Filter ι} {k : ι → Spin} {y : ι → ℝ → Slice} {m : ι → Loads}

theorem b_tendsto_one (ha : Tendsto (fun i => (k i).a) l (𝓝 1)) :
    Tendsto (fun i => (k i).b) l (𝓝 1) := by
  have he := ((tendsto_const_nhds (x := (1:ℝ))).sub (ha.pow 2)).sqrt
  have hr := (tendsto_const_nhds (x := (1:ℝ))).add he
  simpa [Spin.b, Spin.d, Spin.rPlus, Spin.e] using
    (ha.div hr (by norm_num)).pow 2

/-- A bound on every cluster value. Convergence of the powers is not required
to deduce nonextinction, as shown by the next result. -/
theorem power_limit_bounds [l.NeBot] {P : ℝ} (h : ∀ i, EndFlow (k i) (y i) (m i))
    (ha : Tendsto (fun i => (k i).a) l (𝓝 1))
    (hb : ∀ᶠ i in l, concentration (y i) ≤ B)
    (hp : Tendsto (fun i => (m i).powerN) l (𝓝 P)) :
    0 < floorPower B ∧ floorPower B ≤ P ∧ P ≤ Real.pi * B / 4 := by
  obtain ⟨i, hi⟩ := hb.exists
  have hlim := b_tendsto_one ha
  have hlo := hlim.mul_const (floorPower B)
  have hhi := (((tendsto_const_nhds (x := Real.pi)).mul hlim).mul_const B).div_const 4
  rw [one_mul] at hlo
  rw [mul_one] at hhi
  exact ⟨((h i).power_bounds hi).1, le_of_tendsto_of_tendsto hlo hp
    (hb.mono (fun j hj => ((h j).power_bounds hj).2.1)),
    le_of_tendsto_of_tendsto hp hhi (hb.mono (fun j hj => ((h j).power_bounds hj).2.2))⟩

/-- Vanishing power forces the maximum of the two angular square integrals
to tend to infinity. In particular a uniform cap on both prevents extinction. -/
theorem extinction_forces_concentration (h : ∀ i, EndFlow (k i) (y i) (m i))
    (ha : Tendsto (fun i => (k i).a) l (𝓝 1))
    (hp : Tendsto (fun i => (m i).powerN) l (𝓝 0)) :
    Tendsto (fun i => concentration (y i)) l atTop := by
  apply tendsto_atTop.2
  intro C
  let B := max 1 C
  have ht := floor_pos (le_max_left (1:ℝ) C)
  have hb := ((b_tendsto_one ha).mul_const (floorPower B)).sub hp
  rw [one_mul, sub_zero] at hb
  filter_upwards [hb.eventually_const_lt ht] with i hi
  by_contra! hbad
  have hle := ((h i).power_bounds (hbad.le.trans (le_max_right 1 C))).2.1
  exact (not_lt.mpr hle) (sub_pos.mp hi)

theorem EM.extinction_forces_concentration {f : ι → Tensor} {z : ι → ℝ}
    (h : ∀ i, Magnetosphere (k i) (y i) (f i)) (hx : ∀ i, z i ∈ interior)
    (ha : Tendsto (fun i => (k i).a) l (𝓝 1))
    (hp : Tendsto (fun i => surface (k i) (f i) (z i) 0 1) l (𝓝 0)) :
    Tendsto (fun i => concentration (y i)) l atTop :=
  Kerr.extinction_forces_concentration (fun i => (h i).endFlow) ha
    (hp.congr (fun i => (h i).total_eq (hx i)))

end Kerr
