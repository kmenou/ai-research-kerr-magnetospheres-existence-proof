import KerrExtraction.EndStress
import KerrExtraction.MaxwellPower

/-!
# Evaluating the boundary currents from the signed traces

A normal derivative n and a transverse two-form component U are left free.
Consequently the power of every regular trace with these tangential data
is the same. This does not infer existence of all transverse limits.
-/

noncomputable section

open Set

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {t : ℝ}

theorem Slice.Regular.q_at_label {A : Slice} (h : A.Regular)
    (β : ℝ) (ht : t ∈ positiveLabels) :
    A.q β (A.P t) = A.P t * (1 - β * s t) / (s t * A.pt t) := by
  rw [A.q_of_pos _ (h.positive ht), h.slope_formula _ (h.positive ht),
    h.angle_label (Ioc_subset_Icc_self ht)]

theorem Spin.betac_horizon (K : Spin) :
    K.betac 1 = K.a^2 / K.R K.rPlus := by
  simpa only [Spin.radius_one, Spin.beta] using (K.scale_beta zero_lt_one).symm

namespace SignedBoundary

variable (h : SignedBoundary K (endSlopes K Y) L)
include h

theorem outgoing_law (ho : (Y 0).Regular) (ht : t ∈ positiveLabels) :
    L.H ((Y 0).P t) = -L.Ω ((Y 0).P t) * s t * (Y 0).pt t := by
  have hp := ho.positive ht
  have he := (h.signed _ hp).outgoing
  simp only [endSlopes, ho.q_at_label _ ht, Spin.betac_zero, zero_mul, sub_zero, mul_one] at he
  have hs := s_pos ht
  have hv := ho.pt_pos _ ht
  have hn := hp.1.ne'
  field_simp at he
  rw [mul_zero] at he
  linarith only [(mul_eq_zero.mp he).resolve_left hn]

theorem future_law (hi : (Y 1).Regular) (ht : t ∈ positiveLabels) :
    L.H ((Y 1).P t) = -(K.omegaH - L.Ω ((Y 1).P t)) * K.R K.rPlus *
      s t * (Y 1).pt t / K.sigma K.rPlus t := by
  have hp := hi.positive ht
  have he := (h.signed _ hp).future
  have hr := (K.R_pos K.rPlus).ne'
  have hσ := (K.sigma_pos K.rPlus_pos t).ne'
  have hs := s_pos ht
  have hv := hi.pt_pos _ ht
  have hn := hp.1.ne'
  have hh : 1 - K.betac 1 * s t = K.sigma K.rPlus t / K.R K.rPlus := by
    rw [Spin.betac_horizon, Spin.sigma, sub_div, div_self hr, div_mul_eq_mul_div]
  simp only [endSlopes, hi.q_at_label _ ht, hh] at he
  field_simp at he ⊢
  rw [mul_zero] at he
  linarith only [(mul_eq_zero.mp he).resolve_left hn]

theorem outgoing_currents (ho : (Y 0).Regular) (ht : t ∈ positiveLabels) (n U : ℝ) :
    let p := (Y 0).P t
    let v := (Y 0).pt t
    let F := form n v (L.Ω p) U
    let g := K.infinityMetric t
    (-energyCurrent g F 1) = -L.Ω p * L.H p * v ∧
    -axialCurrent g F 1 = -L.H p * v := by
  obtain ⟨he,hj,_⟩ := K.infinity_currents ht n ((Y 0).pt t) (L.Ω ((Y 0).P t)) U
  dsimp only
  rw [he, hj, h.outgoing_law ho ht]
  constructor <;> ring

theorem horizon_currents (hi : (Y 1).Regular) (ht : t ∈ positiveLabels) (n U : ℝ) :
    let p := (Y 1).P t
    let v := (Y 1).pt t
    let F := form n v (L.Ω p) U
    let g := K.horizonMetric t
    energyCurrent g F 1 = -L.Ω p * L.H p * v ∧
    axialCurrent g F 1 = -L.H p * v ∧
    K.R K.rPlus * generatorPair (stressCov g F) K.omegaH =
      -(K.omegaH - L.Ω p) * L.H p * v := by
  have he := K.horizon_currents ht n ((Y 1).pt t) (L.Ω ((Y 1).P t)) U
  have hb := K.horizon_balance ht n ((Y 1).pt t) (L.Ω ((Y 1).P t)) U
  dsimp only at hb ⊢
  rw [← hb, he.1, he.2.1, h.future_law hi ht]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem horizon_dissipation (hi : (Y 1).Regular) (ht : t ∈ positiveLabels) (n U : ℝ) :
    0 < generatorPair (stressCov (K.horizonMetric t)
      (form n ((Y 1).pt t) (L.Ω ((Y 1).P t)) U)) K.omegaH := by
  have hh := (h.horizon_currents hi ht n U).2.2
  have hp := hi.positive ht
  apply (mul_pos_iff_of_pos_left (K.R_pos K.rPlus)).mp
  rw [hh]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr (h.rotation hp).2))
    (h.current_neg hp)) (hi.pt_pos _ ht)

end SignedBoundary
end Kerr

