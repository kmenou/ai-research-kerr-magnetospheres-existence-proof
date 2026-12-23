import KerrExtraction.Metric

/-!
# The electromagnetic stress tensor in rationalized units

Indices 0, 1, 2, 3 indicate T, r, t, φ. The covariant tensor is
Tᵢⱼ = Fᵢₐ gᵃᵇ Fⱼᵦ − gᵢⱼ Fₐᵦ Fᵃᵇ / 4. A raised index on T gives
the Killing currents. The functions for outward flux below include the
coordinate volume density but have not yet been integrated in azimuth.
-/

noncomputable section

open Matrix

namespace Kerr

def wedge (v w : Index → ℝ) : Mat :=
  Matrix.of (fun i j => v i * w j - v j * w i)

def form (pr pt Ω U : ℝ) : Mat :=
  wedge ![0, pr, pt, 0] ![-Ω, 0, 0, 1] +
    U • wedge ![0, 1, 0, 0] ![0, 0, 1, 0]

theorem form_entries (pr pt Ω U : ℝ) :
    form pr pt Ω U =
    !![0, Ω*pr, Ω*pt, 0;
       -Ω*pr, 0, U, pr;
       -Ω*pt, -U, 0, pt;
       0, -pr, -pt, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form, wedge] <;> ring

theorem form_skew (pr pt Ω U : ℝ) : (form pr pt Ω U)ᵀ = -form pr pt Ω U := by
  ext i j
  simp [form, wedge]
  ring

/-- Degeneracy of the electromagnetic two-form in four dimensions. -/
def pfaffian4 (F : Mat) : ℝ := F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2

theorem form_degenerate (pr pt Ω U : ℝ) : pfaffian4 (form pr pt Ω U) = 0 := by
  rw [form_entries]
  simp [pfaffian4]
  ring

/-- Both indices raised by the actual matrix inverse. -/
def raiseBoth (g F : Mat) : Mat := g⁻¹ * F * (g⁻¹)ᵀ

/-- Contraction Fᵢⱼ Fⁱʲ. -/
def fieldSquare (g F : Mat) : ℝ := ∑ i, ∑ j, F i j * raiseBoth g F i j

def stressCov (g F : Mat) : Mat :=
  F * g⁻¹ * Fᵀ - (fieldSquare g F / 4) • g

def stress (g F : Mat) : Mat := g⁻¹ * stressCov g F

theorem stress_mixed (g F : Mat) (h : IsUnit g.det) (hs : gᵀ = g) :
    stress g F = raiseBoth g F * Fᵀ - (fieldSquare g F / 4) • (1 : Mat) := by
  rw [stress, stressCov, mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul g h,
    raiseBoth, Matrix.transpose_nonsing_inv, hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem stress_off_diagonal (g F : Mat) (h : IsUnit g.det) (hs : gᵀ = g)
    {i j : Index} (hne : i ≠ j) :
    stress g F i j = ∑ k, raiseBoth g F i k * F j k := by
  rw [stress_mixed g F h hs]
  simp [Matrix.mul_apply, hne]

/-- Densitized time-translation energy current with the outward-positive sign. -/
def energyCurrent (g F : Mat) (i : Index) : ℝ :=
  -(Real.sqrt (-g.det) * stress g F i 0)

/-- Densitized axial angular momentum current. -/
def axialCurrent (g F : Mat) (i : Index) : ℝ :=
  Real.sqrt (-g.det) * stress g F i 3

namespace Spin

variable (K : Spin)

/-- The field ansatz of the manuscript in the open exterior. -/
def field (r t pr pt Ω H : ℝ) : Mat :=
  form pr pt Ω (K.sigma r t * H / (K.delta r * s t))

theorem det_unit {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IsUnit (K.metric r t).det := by
  rw [K.det_metric hr ht]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _
    (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'))

/-- Only the four entries tangent to the orbit space are needed for the fluxes. -/
theorem raised_orbit {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (pr pt Ω H : ℝ) :
    let G := raiseBoth (K.metric r t) (K.field r t pr pt Ω H)
    G 1 1 = 0 ∧ G 1 2 = H / K.sigma r t ∧ G 2 1 = -(H / K.sigma r t) ∧ G 2 2 = 0 := by
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  have hΔ := (K.delta_pos hr).ne'
  have hs := (s_pos ht).ne'
  simp [raiseBoth, K.inv_metric hr ht, Matrix.mul_apply, Fin.sum_univ_four,
    circular, field, form_entries]
  constructor <;> field_simp

theorem stress_orbit {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (pr pt Ω H : ℝ) :
    let T := stress (K.metric r t) (K.field r t pr pt Ω H)
    T 1 0 = H / K.sigma r t * (Ω*pt) ∧ T 2 0 = -(H / K.sigma r t) * (Ω*pr) ∧
    T 1 3 = H / K.sigma r t * (-pt) ∧ T 2 3 = -(H / K.sigma r t) * (-pr) := by
  obtain ⟨h11, h12, h21, h22⟩ := K.raised_orbit hr ht pr pt Ω H
  have e {i j : Index} (h : i ≠ j) := stress_off_diagonal (K.metric r t) (K.field r t pr pt Ω H)
    (K.det_unit hr ht) (K.metric_symmetric r t) h
  simp only [e (by decide : (1 : Index) ≠ 0), e (by decide : (2 : Index) ≠ 0),
    e (by decide : (1 : Index) ≠ 3), e (by decide : (2 : Index) ≠ 3),
    Fin.sum_univ_four, h11, h12, h21, h22]
  simp [field, form_entries]

/-- Local stress-energy and angular momentum fluxes for arbitrary first derivatives.
No positivity or field equation has been used. -/
theorem currents {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (pr pt Ω H : ℝ) :
    let g := K.metric r t
    let F := K.field r t pr pt Ω H
    energyCurrent g F 1 = -Ω*H*pt ∧ energyCurrent g F 2 = Ω*H*pr ∧
    axialCurrent g F 1 = -H*pt ∧ axialCurrent g F 2 = H*pr := by
  obtain ⟨h10, h20, h13, h23⟩ := K.stress_orbit hr ht pr pt Ω H
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  simp only [energyCurrent, axialCurrent, K.volume_factor hr ht, h10, h20, h13, h23]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

end Spin

end Kerr
