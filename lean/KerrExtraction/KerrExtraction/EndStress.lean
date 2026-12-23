import KerrExtraction.ChartMetrics

/-!
# Direct stress calculation at the horizon and at null infinity

At the future horizon the transverse coordinate is r. In the outgoing
conformal chart it is x, which decreases towards infinity. The sign reversal
in the second flux is explicit. All transverse field data are arbitrary.
-/

noncomputable section

namespace Kerr.Spin

variable (K : Spin) {t : ℝ}

theorem horizon_normal (t : ℝ) :
    1 + K.omegaH * (-K.a*s t) = K.sigma K.rPlus t / K.R K.rPlus := by
  rw [omegaH_eq, sigma]
  have hn := (K.R_pos K.rPlus).ne'
  field_simp
  ring

theorem horizon_normal_pos (t : ℝ) : 0 < 1 + K.omegaH * (-K.a*s t) := by
  rw [horizon_normal]
  exact div_pos (K.sigma_pos K.rPlus_pos t) (K.R_pos _)

theorem horizon_det (ht : t ∈ positiveLabels) :
    (K.horizonMetric t).det = -(K.sigma K.rPlus t)^2 := by
  rw [horizonMetric_eq, nullMetric.det, horizon_normal]
  have hr := (K.R_pos K.rPlus).ne'
  have hσ := (K.sigma_pos K.rPlus_pos t).ne'
  have hs := (s_pos ht).ne'
  field_simp

theorem infinity_det (ht : t ∈ positiveLabels) :
    (K.infinityMetric t).det = -(K.rPlus^3)^2 := by
  rw [infinityMetric_eq, nullMetric.det, zero_mul, add_zero]
  have hs := (s_pos ht).ne'
  field_simp

theorem horizon_generator (t : ℝ) : generatorPair (K.horizonMetric t) K.omegaH = 0 := by
  rw [horizonMetric_eq, nullMetric.generator_null]

theorem infinity_generator (t : ℝ) : generatorPair (K.infinityMetric t) 0 = 0 := by
  rw [infinityMetric_eq, nullMetric.generator_null]

theorem horizon_currents (ht : t ∈ positiveLabels) (pr pt Ω U : ℝ) :
    let F := form pr pt Ω U
    let g := K.horizonMetric t
    let W := K.R K.rPlus * s t * pt^2 / K.sigma K.rPlus t
    energyCurrent g F 1 = Ω * (K.omegaH - Ω) * W ∧
    axialCurrent g F 1 = (K.omegaH - Ω) * W ∧
    generatorPair (stressCov g F) K.omegaH = (K.omegaH - Ω)^2 * W / K.R K.rPlus := by
  have hr := K.R_pos K.rPlus
  have hσ := K.sigma_pos K.rPlus_pos t
  have hs := s_pos ht
  have hc := (div_pos (mul_pos hs (sq_pos_of_pos hr)) hσ).ne'
  have hg := (div_pos hσ hs).ne'
  have hn := (K.horizon_normal_pos t).ne'
  obtain ⟨he, hj⟩ := nullMetric.transverse_stress hc hg hn pr pt Ω U
  have hq := nullMetric.generator_stress hc hg hn pr pt Ω U
  have hv : Real.sqrt (-(K.horizonMetric t).det) = K.sigma K.rPlus t := by
    rw [horizon_det K ht, neg_neg, Real.sqrt_sq hσ.le]
  dsimp only [energyCurrent, axialCurrent]
  rw [hv, horizonMetric_eq, he, hj, hq, K.horizon_normal]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem infinity_currents (ht : t ∈ positiveLabels) (px pt Ω U : ℝ) :
    let F := form px pt Ω U
    let g := K.infinityMetric t
    (-energyCurrent g F 1) = Ω^2 * s t * pt^2 ∧
    -axialCurrent g F 1 = Ω * s t * pt^2 ∧
    generatorPair (stressCov g F) 0 = Ω^2 * s t * pt^2 / K.rPlus^2 := by
  have hr := K.rPlus_pos
  have hs := s_pos ht
  have hc := (mul_pos hs (sq_pos_of_pos hr)).ne'
  have hg := (div_pos (sq_pos_of_pos hr) hs).ne'
  have hn : K.rPlus + 0 * (-K.rPlus*K.a*s t) ≠ 0 := by simpa using hr.ne'
  obtain ⟨he, hj⟩ := nullMetric.transverse_stress hc hg hn px pt Ω U
  have hq := nullMetric.generator_stress hc hg hn px pt Ω U
  have hv : Real.sqrt (-(K.infinityMetric t).det) = K.rPlus^3 := by
    rw [infinity_det K ht, neg_neg, Real.sqrt_sq (pow_pos hr _).le]
  dsimp only [energyCurrent, axialCurrent]
  rw [hv, infinityMetric_eq, he, hj, hq, zero_mul, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The horizon balance is a direct tensor identity, independent of either load law. -/
theorem horizon_balance (ht : t ∈ positiveLabels) (pr pt Ω U : ℝ) :
    let F := form pr pt Ω U
    let g := K.horizonMetric t
    K.omegaH * axialCurrent g F 1 - energyCurrent g F 1 =
      K.R K.rPlus * generatorPair (stressCov g F) K.omegaH := by
  obtain ⟨he, hj, hq⟩ := K.horizon_currents ht pr pt Ω U
  dsimp only
  rw [he, hj, hq, mul_div_cancel₀ _ (K.R_pos _).ne']
  ring

theorem horizon_extraction_iff (ht : t ∈ positiveLabels) (pr Ω U : ℝ) {pt : ℝ}
    (hn : pt ≠ 0) :
    0 < energyCurrent (K.horizonMetric t) (form pr pt Ω U) 1 ↔
      0 < Ω ∧ Ω < K.omegaH := by
  rw [(K.horizon_currents ht pr pt Ω U).1]
  have hw := div_pos (mul_pos (mul_pos (K.R_pos K.rPlus) (s_pos ht))
    (sq_pos_of_ne_zero hn)) (K.sigma_pos K.rPlus_pos t)
  rw [mul_pos_iff_of_pos_right hw, mul_pos_iff, sub_pos]
  exact or_iff_left (fun hh => by linarith [hh.1, hh.2, K.omegaH_pos])

end Kerr.Spin

