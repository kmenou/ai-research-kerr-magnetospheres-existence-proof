import KerrExtraction.RawPole

/-!
# Polar extraction coefficients for unequal vanishing orders

N and M below are the orders of the flux itself, one more than those
of its angular density. The ordinary half-speed law is the case N=M.
-/

noncomputable section

open Set Filter Topology ContDiff

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {L : Loads} {w j u v x r : ℝ} {m n : ℕ}

theorem Slice.Regular.smooth_pole_order {Z : Slice} {β : ℝ} (h : Z.Regular) (hβ : 0 ≤ β)
    (hv : Tendsto (Z.q β) (𝓝[positiveLabels] 0) (𝓝 v)) (hp : 0 < v)
    (hr : 0 < r) (hs : ContDiffOn ℝ ∞ Z.pt (Icc 0 r)) :
    ∃ n : ℕ, ∃ c > 0, Coeff Z.pt n c ∧ v = 1/(2*(n+1:ℝ)) := by
  haveI := positive_at_axis
  obtain ⟨k,hk⟩ := exists_pole_index hp
  obtain ⟨n,_,c,hc,he⟩ := h.pole_order hβ hv hk hr (hs.of_le (WithTop.coe_le_coe.mpr le_top))
  exact ⟨n,c,hc,he,tendsto_nhds_unique hv (h.slope_order β he hc)⟩

theorem SignedBoundary.smooth_orders (h : SignedBoundary K (endSlopes K Y) L)
    (ho : (Y 0).Regular) (hi : (Y 1).Regular) (hl : PolarLoads L w j)
    (hr : 0 < r) (h₀ : ContDiffOn ℝ ∞ (Y 0).pt (Icc 0 r))
    (h₁ : ContDiffOn ℝ ∞ (Y 1).pt (Icc 0 r)) :
    ∃ m n : ℕ, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ Coeff (Y 0).pt m u ∧ Coeff (Y 1).pt n v ∧
      w = K.omegaH * (n+1:ℝ) / ((n+1:ℝ)+(m+1:ℝ)) ∧
      j = 2*K.omegaH*(n+1:ℝ)*(m+1:ℝ) / ((n+1:ℝ)+(m+1:ℝ)) := by
  obtain ⟨hw,hw',hj⟩ := h.polar_strict ho hi hl
  have hj' := K.omegaH_pos.trans_le hj
  obtain ⟨hA,hB⟩ := h.polar_slopes ho hi hl
  obtain ⟨m,u,hu,hm,ea⟩ := ho.smooth_pole_order (K.betac_nonneg _) hA (div_pos hw hj') hr h₀
  obtain ⟨n,v,hv,hn,eb⟩ := hi.smooth_pole_order (K.betac_nonneg _) hB
    (div_pos (sub_pos.mpr hw') hj') hr h₁
  field_simp at ea eb
  refine ⟨m,n,u,v,hu,hv,hm,hn,?_,?_⟩
  · field_simp
    linarith only [ea,eb]
  · field_simp
    linarith only [congrArg (fun a => a * (n+1:ℝ)) ea,congrArg (fun a => a * (m+1:ℝ)) eb]

theorem EM.Magnetosphere.power_orders (h : EM.Magnetosphere K Y F)
    (hx : x ∈ interior) (ho : Coeff (Y 0).pt m u) (hi : Coeff (Y 1).pt n v)
    (hu : 0 < u) (hv : 0 < v) :
    let M := (m+1:ℝ)
    let N := (n+1:ℝ)
    let G := EM.loads K Y F
    Tendsto G.Ω (𝓝[positiveLabels] 0) (𝓝 (K.omegaH * N / (N+M))) ∧
    HasDerivWithinAt G.H (-(2*K.omegaH*N*M/(N+M))) labels 0 ∧
    Tendsto (fun p => EM.capPower K Y F x p / p^2) (𝓝[positiveLabels] 0)
      (𝓝 (Real.pi*K.b*M*N^2/(2*(N+M)^2))) := by
  have h₀ : Tendsto (endSlopes K Y).qo (𝓝[positiveLabels] 0) (𝓝 (1/(2*(m+1:ℝ)))) :=
    h.infinity.regular.slope_order _ ho hu
  have h₁ : Tendsto (endSlopes K Y).qi (𝓝[positiveLabels] 0) (𝓝 (1/(2*(n+1:ℝ)))) :=
    h.horizon.regular.slope_order _ hi hv
  obtain ⟨hω,hH,_,hP⟩ := h.polar_power hx h₀ h₁ (by positivity)
  dsimp only
  have hs : 1/(2*(m+1:ℝ)) + 1/(2*(n+1:ℝ)) =
      ((n+1:ℝ) + (m+1:ℝ))/(2*(m+1:ℝ)*(n+1:ℝ)) := by
    field_simp
  rw [hs] at hω hH hP
  refine ⟨?_,?_,?_⟩
  · convert hω using 2
    field_simp
  · convert hH using 1
    field_simp
  · convert hP using 2
    field_simp
    ring

end Kerr

