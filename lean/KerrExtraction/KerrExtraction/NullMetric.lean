import KerrExtraction.Charts

/-!
# A regular metric at a null boundary

Indices are (time, transverse coordinate, t, azimuth). In the azimuthal
and time components, the restriction of the metric is C(dφ − w dT)².
The transverse coordinate can increase either outward or inward.
-/

noncomputable section

open Matrix

namespace Kerr

def shiftedBlock (A B C D E G : ℝ) : Mat :=
  !![A, D, 0, B;
     D, 0, 0, E;
     0, 0, G, 0;
     B, E, 0, C]

theorem shiftedBlock_det (A B C D E G : ℝ) :
    (shiftedBlock A B C D E G).det = -G * (A * E^2 - 2 * B * D * E + C * D^2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [shiftedBlock, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

def nullMetric (w C D E G : ℝ) := shiftedBlock (w^2 * C) (-w*C) C D E G

namespace nullMetric

variable {w C D E G : ℝ}

theorem symmetric (w C D E G : ℝ) : (nullMetric w C D E G)ᵀ = nullMetric w C D E G := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det (w C D E G : ℝ) :
    (nullMetric w C D E G).det = -(G * C * (D + w * E)^2) := by
  rw [nullMetric, shiftedBlock_det]
  ring

theorem unit (hc : C ≠ 0) (hg : G ≠ 0) (hn : D + w*E ≠ 0) :
    IsUnit (nullMetric w C D E G).det := by
  rw [det, isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hg hc) (pow_ne_zero _ hn))

theorem generator (w C D E G : ℝ) (i : Index) :
    nullMetric w C D E G 0 i + w * nullMetric w C D E G 3 i =
    if i = 1 then D + w * E else 0 := by
  fin_cases i <;> simp [nullMetric, shiftedBlock]
  ring

theorem inv (hc : C ≠ 0) (hg : G ≠ 0) (hn : D + w*E ≠ 0) :
    let N := D + w*E
    (nullMetric w C D E G)⁻¹ =
      !![E^2/(C*N^2),   1/N, 0, -D*E/(C*N^2);
         1/N,           0,   0, w/N;
         0,             0,   G⁻¹, 0;
         -D*E/(C*N^2), w/N, 0, D^2/(C*N^2)] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, nullMetric, shiftedBlock, hg]
  all_goals field_simp [hn]
  all_goals ring

theorem raised (hc : C ≠ 0) (hg : G ≠ 0) (hn : D + w*E ≠ 0) (pr pt Ω U : ℝ) :
    let R := raiseBoth (nullMetric w C D E G) (form pr pt Ω U)
    R 1 1 = 0 ∧ R 1 2 = (Ω-w)*pt / ((D+w*E)*G) := by
  simp only [raiseBoth, inv hc hg hn, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.transpose_apply, form_entries]
  simp
  field_simp
  ring

theorem transverse_stress (hc : C ≠ 0) (hg : G ≠ 0) (hn : D + w*E ≠ 0)
    (pr pt Ω U : ℝ) :
    let T := stress (nullMetric w C D E G) (form pr pt Ω U)
    T 1 0 = Ω*(Ω-w)*pt^2 / ((D+w*E)*G) ∧ T 1 3 = -(Ω-w)*pt^2 / ((D+w*E)*G) := by
  obtain ⟨h11, h12⟩ := raised hc hg hn pr pt Ω U
  have hT {j : Index} (hj : 1 ≠ j) := stress_off_diagonal _ (form pr pt Ω U)
    (unit hc hg hn) (symmetric _ _ _ _ _) hj
  simp only [hT (by decide : (1:Index) ≠ 0), hT (by decide : (1:Index) ≠ 3),
    Fin.sum_univ_four, h11, h12]
  simp [form_entries]
  constructor <;> ring

end nullMetric

/-- Contraction with a vector proportional to ∂T + w∂φ. -/
def generatorPair (A : Mat) (w : ℝ) :=
  A 0 0 + w * A 3 0 + w * (A 0 3 + w * A 3 3)

theorem nullMetric.generator_null (w C D E G : ℝ) :
    generatorPair (nullMetric w C D E G) w = 0 := by
  simp [generatorPair, nullMetric.generator]

theorem nullMetric.generator_stress {w C D E G : ℝ}
    (hc : C ≠ 0) (hg : G ≠ 0) (hn : D + w*E ≠ 0) (pr pt Ω U : ℝ) :
    generatorPair (stressCov (nullMetric w C D E G) (form pr pt Ω U)) w =
      (Ω-w)^2 * pt^2 / G := by
  let g := nullMetric w C D E G
  let F := form pr pt Ω U
  have he : g * stress g F = stressCov g F := by
    rw [stress, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (nullMetric.unit hc hg hn), one_mul]
  have hmul (j : Index) : stressCov g F 0 j + w * stressCov g F 3 j =
      (D + w*E) * stress g F 1 j := by
    rw [← he]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, g, nullMetric, shiftedBlock]
    simp
    ring
  have hh := nullMetric.transverse_stress hc hg hn pr pt Ω U
  change generatorPair (stressCov g F) w = _
  rw [generatorPair, hmul 0, hmul 3]
  dsimp only [g, F]
  rw [hh.1, hh.2]
  field_simp
  ring

end Kerr

