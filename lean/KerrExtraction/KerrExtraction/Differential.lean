import KerrExtraction.FieldEquations

/-!
# Joint differentiability of the flux potential

A ray derivative and a continuous angular derivative suffice. This allows
the mixed partial identities to be justified from the potential itself.
-/

noncomputable section

open Set Filter Topology Asymptotics

namespace Kerr

def psi (Y : ℝ → Slice) (z : Point) := (Y z.1).P z.2
def psiR (Y : ℝ → Slice) (z : Point) := (Y z.1).pr z.2
def psiT (Y : ℝ → Slice) (z : Point) := (Y z.1).pt z.2

def psiD (K : Spin) (Y : ℝ → Slice) (z : Point) : Point →L[ℝ] ℝ :=
  (K.drdx z.1 * psiR Y z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    psiT Y z • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem psiD_apply (K : Spin) (Y : ℝ → Slice) (z v : Point) :
    psiD K Y z v = K.drdx z.1 * psiR Y z * v.1 + psiT Y z * v.2 := rfl

variable {K : Spin} {Y : ℝ → Slice} {z : Point}

theorem FluxChart.secant_near (h : FluxChart K Y) (hz : z ∈ openBox) :
    ∃ v : Point → ℝ, Tendsto v (𝓝 0) (𝓝 (psiT Y z)) ∧
      ∀ᶠ d : Point in 𝓝 0, psi Y (z + d) - (Y (z.1+d.1)).P z.2 = v d * d.2 := by
  have ex (d : Point) : ∃ u ∈ uIcc z.2 (z.2+d.2),
      z+d ∈ openBox → psi Y (z+d) - (Y (z.1+d.1)).P z.2 = (Y (z.1+d.1)).pt u * d.2 := by
    by_cases hm : z+d ∈ openBox
    · obtain ⟨u, hu, he⟩ := (h.regular _ hm.1).secant (Ioo_subset_Icc_self hz.2)
        (Ioo_subset_Icc_self hm.2)
      simp only [Prod.snd_add, add_sub_cancel_left] at he
      exact ⟨u,hu,fun _ => he⟩
    exact ⟨z.2,left_mem_uIcc,fun hx => False.elim (hm hx)⟩
  choose u hu he using ex
  refine ⟨fun d => (Y (z.1+d.1)).pt (u d), ?_, ?_⟩
  · have h₁ : Tendsto (fun d : Point => z.1+d.1) (𝓝 0) (𝓝 z.1) := by
      simpa using (continuousAt_const (y := z.1) (x := (0:Point))).add
        continuousAt_fst |>.tendsto
    have h₂ : Tendsto (fun d : Point => z.2+d.2) (𝓝 0) (𝓝 z.2) := by
      simpa using (continuousAt_const (y := z.2) (x := (0:Point))).add
        continuousAt_snd |>.tendsto
    have hl := (tendsto_const_nhds (x := z.2)).min h₂
    have hr := (tendsto_const_nhds (x := z.2)).max h₂
    rw [min_self] at hl
    rw [max_self] at hr
    have hl' : Tendsto u (𝓝 0) (𝓝 z.2) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      hl hr (fun d => (hu d).1) (fun d => (hu d).2)
    exact (h.joint_pt _ hz).tendsto.comp (h₁.prodMk_nhds hl')
  · have hh : Tendsto (fun d => z+d) (𝓝 0) (𝓝 z) := by
      simpa using ((tendsto_const_nhds (x := z)).add (tendsto_id (x := (𝓝 (0:Point)))))
    exact (hh.eventually (openBox_open.eventually_mem hz)).mono he

theorem FluxChart.differential (h : FluxChart K Y) (hz : z ∈ openBox) :
    HasFDerivAt (psi Y) (psiD K Y z) z := by
  obtain ⟨v,hv,he⟩ := h.secant_near hz
  have hv' := hv.sub (tendsto_const_nhds (x := psiT Y z))
  rw [sub_self] at hv'
  have h₀ := (isLittleO_one_iff ℝ).mpr hv'
  have h₁ : (fun d : Point => d.1) =O[𝓝 0] (fun d => d) := isBigO_fst_prod
  have h₂ : (fun d : Point => d.2) =O[𝓝 0] (fun d => d) := isBigO_snd_prod
  have ht := h₀.smul_isBigO h₂
  simp only [one_smul, smul_eq_mul] at ht
  have hx : Tendsto (fun d : Point => d.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  have hr := ((hasDerivAt_iff_isLittleO_nhds_zero.mp (h.radial _ hz.1 _ hz.2)).comp_tendsto
    hx).trans_isBigO h₁
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine (hr.add ht).congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with d hd
  simp only [Function.comp_apply, smul_eq_mul, psiD_apply, psiR]
  change _ = psi Y (z+d) - (Y z.1).P z.2 - _
  linear_combination -hd

end Kerr
