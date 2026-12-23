import KerrExtraction.Light
import KerrExtraction.MaxwellEnds

/-!
# The electromagnetic invariant and its sign

At a light surface a nonzero current suffices for strict magnetic dominance.
The extracting sign gives this without a separate dominance assumption.
-/

noncomputable section

open Set Matrix

namespace Kerr

theorem raise_skew (g F : Mat) (hf : Fᵀ = -F) : (raiseBoth g F)ᵀ = -raiseBoth g F := by
  rw [raiseBoth, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    hf, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem form_contraction {G : Mat} (hg : Gᵀ = -G) (pr pt Ω U : ℝ) :
    (∑ i, ∑ j, form pr pt Ω U i j * G i j) =
      2 * (pr * (Ω * G 0 1 - G 3 1) + pt * (Ω * G 0 2 - G 3 2) + U * G 1 2) := by
  have hs (i j : Index) : G j i = -G i j := congrArg (fun A : Mat => A i j) hg
  simp [form_entries, Fin.sum_univ_four, hs 0 1, hs 0 2, hs 1 2, hs 1 3, hs 2 3]
  ring

namespace Spin

variable (K : Spin) {r t : ℝ}

/-- The angular and radial derivatives of the flux enter with positive weights. -/
def gradientSq (r t pr pt : ℝ) := K.delta r * pr^2 + s t * pt^2

theorem gradientSq_pos (hr : K.rPlus < r) (ht : t ∈ positiveLabels) {pt : ℝ}
    (hv : 0 < pt) (pr : ℝ) : 0 < K.gradientSq r t pr pt :=
  add_pos_of_nonneg_of_pos (mul_nonneg (K.delta_pos hr).le (sq_nonneg _))
    (mul_pos (s_pos ht) (sq_pos_of_pos hv))

theorem field_invariant (hr : K.rPlus < r) (ht : t ∈ positiveLabels) (pr pt Ω H : ℝ) :
    let F := K.field r t pr pt Ω H
    K.sigma r t * K.delta r * s t * fieldSquare (K.metric r t) F / 2 =
      K.light r t Ω * K.gradientSq r t pr pt + K.sigma r t * H^2 := by
  let F := K.field r t pr pt Ω H
  let G := K.densitize r t F
  have hf : Fᵀ = -F := form_skew _ _ _ _
  have hg : Gᵀ = -G := by
    unfold G densitize
    rw [Matrix.transpose_smul, raise_skew _ _ hf, smul_neg]
  have hc : K.sigma r t * fieldSquare (K.metric r t) F =
      ∑ i, ∑ j, F i j * G i j := by
    simp only [fieldSquare, G, densitize, K.volume_factor hr ht, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm (K.sigma r t)]
  have hw : G 1 2 = H := by
    simp only [G, densitize, F, K.volume_factor hr ht, Matrix.smul_apply, smul_eq_mul,
      (K.raised_orbit hr ht pr pt Ω H).2.1, mul_div_cancel₀ _ (K.sigma_pos
        (K.rPlus_pos.trans hr) t).ne']
  have hr' : s t * (Ω * G 0 1 - G 3 1) = K.light r t Ω * pr :=
    (K.densitize_killing hr ht pr pt Ω H).2.2.1
  have ht' : K.delta r * (Ω * G 0 2 - G 3 2) = K.light r t Ω * pt :=
    (K.densitize_killing hr ht pr pt Ω H).2.2.2
  change K.sigma r t * K.delta r * s t * fieldSquare (K.metric r t) F / 2 = _
  rw [show K.sigma r t * K.delta r * s t * fieldSquare (K.metric r t) F =
      K.delta r * s t * (K.sigma r t * fieldSquare (K.metric r t) F) by ring, hc]
  change K.delta r * s t * (∑ i, ∑ j, form pr pt Ω (_ / _) i j * G i j) / 2 = _
  rw [form_contraction hg, hw]
  have hΔ := (K.delta_pos hr).ne'
  have hs := (s_pos ht).ne'
  have hc' : K.delta r * s t * (K.sigma r t * H / (K.delta r * s t)) = K.sigma r t * H :=
    mul_div_cancel₀ _ (mul_ne_zero hΔ hs)
  unfold gradientSq
  linear_combination K.delta r * pr * hr' + s t * pt * ht' + H * hc'

theorem magnetic_of_light (hr : K.rPlus < r) (ht : t ∈ positiveLabels)
    (pr pt Ω H : ℝ) (hl : 0 ≤ K.light r t Ω) (hh : H ≠ 0) :
    0 < fieldSquare (K.metric r t) (K.field r t pr pt Ω H) := by
  have hσ := K.sigma_pos (K.rPlus_pos.trans hr) t
  have hΔ := K.delta_pos hr
  have hs := s_pos ht
  have hg : 0 ≤ K.gradientSq r t pr pt := by unfold gradientSq; positivity
  have he := K.field_invariant hr ht pr pt Ω H
  dsimp only at he
  have hp := add_pos_of_nonneg_of_pos (mul_nonneg hl hg) (mul_pos hσ (sq_pos_of_ne_zero hh))
  rw [← he, div_pos_iff_of_pos_right zero_lt_two] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end Spin

theorem EM.Magnetosphere.magnetic_of_light {K : Spin} {Y : ℝ → Slice} {F : Tensor}
    (h : EM.Magnetosphere K Y F) {x t : ℝ} (hx : x ∈ interior) (ht : t ∈ positiveLabels)
    (hl : 0 ≤ K.light (K.radius x) t (EM.rotation F (x,t))) :
    0 < fieldSquare (K.metric (K.radius x) t) (F (x,t)) := by
  have hh := (h.pointwise hx ht).2.2.1.ne
  rw [h.field_eq hx ht]
  exact K.magnetic_of_light (K.radius_ext hx) ht _ _ _ _ hl hh

end Kerr
