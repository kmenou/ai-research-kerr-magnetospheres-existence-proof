import KerrExtraction.ConeForce

/-!
# Exact stationary force-free fields on an open angular sector

For prescribed differentiable angular profiles V = P_t and J = H(P),
the constant J² − V²/a² gives a complete force test and determines both
the electromagnetic sign and the causal type of a nonzero current.
-/

noncomputable section

open Set Filter Topology Matrix Kerr.EM

namespace Kerr.Cone

def SquareLaw (K : Spin) (V J : ℝ → ℝ) (b : ℝ) :=
  ∀ t ∈ interior, J t ^ 2 - V t ^ 2 / K.a^2 = b

structure Exact (K : Spin) (F : Tensor) : Prop where
  components_diff : ∀ z ∈ openBox, ∀ i j, DifferentiableAt ℝ (component F i j) z
  lifted_diff : ∀ z ∈ openBox, ∀ i j, DifferentiableAt ℝ (lifted K F i j) z
  skew : ∀ z ∈ openBox, (F z)ᵀ = -F z
  degenerate : ∀ z ∈ openBox, pfaffian4 (F z) = 0
  closed : ∀ z ∈ openBox, ClosedAt K F z
  force_free : ∀ z ∈ openBox, ForceFreeAt K F z

namespace Matches

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {z : Point} {b v j : ℝ}
  (h : Matches K V J F)
include h

theorem exact_iff (hv : ∀ t ∈ interior, DifferentiableAt ℝ V t)
    (hj : ∀ t ∈ interior, DifferentiableAt ℝ J t) :
    Exact K F ↔ ∃ b, SquareLaw K V J b := by
  let D := fun t => J t^2 - V t^2 / K.a^2
  have he (x t : ℝ) (hx : x ∈ interior) (ht : t ∈ interior) :
      ForceFreeAt K F (x,t) ↔ HasDerivAt D 0 t :=
    h.force_derivative (show (x,t) ∈ openBox from ⟨hx,ht⟩)
      (hv _ ht).hasDerivAt (hj _ ht).hasDerivAt
  constructor
  · intro hf
    have hd : ∀ t ∈ interior, HasDerivAt D 0 t := fun t ht =>
      (he reference t reference_mem ht).mp (hf.force_free _ ⟨reference_mem,ht⟩)
    exact ⟨D reference,fun _ ht => const_on_interior hd ht reference_mem⟩
  rintro ⟨b,hb⟩
  refine ⟨(fun _ hz => h.differentiable hz (hv _ hz.2).hasDerivAt (hj _ hz.2).hasDerivAt),
    (fun _ hz => h.lifted_derivatives hz (hv _ hz.2).hasDerivAt (hj _ hz.2).hasDerivAt),
    fun _ hz => h.skew hz,fun _ hz => h.degenerate hz,
    (fun _ hz => h.closed hz (hv _ hz.2).hasDerivAt),?_⟩
  intro z hz
  apply (he z.1 z.2 hz.1 hz.2).mpr
  apply (hasDerivAt_const _ b).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hz.2.1 hz.2.2] with t ht
  exact hb t ht

theorem current_sign_identity (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) (hf : ForceFreeAt K F z) (hc : SquareLaw K V J b) :
    J z.2 ^ 2 * normSq (blMetric K z) (current K F z) =
      -(K.sigma (K.radius z.1) z.2 / K.delta (K.radius z.1)) * b * (v^2 / K.a^2) := by
  have he := (h.force_iff hz hv hj).mp hf
  rw [h.current_norm hz hv hj, ← hc _ hz.2]
  linear_combination -(K.sigma (K.radius z.1) z.2 / K.delta (K.radius z.1)) *
    (V z.2 * v / K.a^2 + J z.2 * j) * he

theorem magnetic_timelike (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) (hf : ForceFreeAt K F z)
    (hc : SquareLaw K V J b) (hb : 0 < b) (hn : v ≠ 0) :
    0 < fieldSquare (blMetric K z) (F z) ∧
    normSq (blMetric K z) (current K F z) < 0 := by
  have hΔ := K.delta_pos (K.radius_ext hz.1)
  have hs := s_pos (Ioo_subset_Ioc_self hz.2)
  have hσ := K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2
  have ha := K.pos
  have he := h.invariant hz
  rw [hc _ hz.2] at he
  have hp := he.symm ▸ hb
  rw [div_pos_iff_of_pos_right zero_lt_two] at hp
  refine ⟨pos_of_mul_pos_right hp (by positivity),?_⟩
  by_contra! hbad
  have hh := mul_nonneg (sq_nonneg (J z.2)) hbad
  rw [h.current_sign_identity hz hv hj hf hc] at hh
  exact (not_lt.mpr hh) (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hσ hΔ)) hb)
    (div_pos (sq_pos_of_ne_zero hn) (sq_pos_of_pos ha)))

end Matches
end Kerr.Cone
