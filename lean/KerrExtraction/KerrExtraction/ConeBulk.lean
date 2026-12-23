import KerrExtraction.ConeAxis

/-!
# Two regular-axis bulk witnesses

These two explicit null fields satisfy the complete exterior equations.
The ingoing field passes the future chart test, the outgoing field the
infinity chart test. No choice of sign passes both tests.
-/

noncomputable section

open Set Filter Topology Matrix Kerr.EM

namespace Kerr.Cone.Example

variable {K : Spin} {ε c x t z : ℝ} {u : Point}

theorem exact_radial (K : Spin) (he : ε^2 = 1) : Exact K (radialField K ε) :=
  ((radial_matches K ε).exact_iff
    (fun t _ => (velocity_deriv t).differentiableAt)
    (fun _ ht => current_diff K ε le_rfl ht)).mpr ⟨0,law K he le_rfl⟩

theorem bulk (K : Spin) (he : ε^2 = 1) : Solution K slices (radialField K ε) := by
  have hf := exact_radial K he
  refine ⟨⟨fun _ _ => regular,?_,?_,hf.components_diff,
    fun _ _ i j => radial_continuous _ _ _ i j,?_,?_,?_⟩,hf.closed,hf.force_free⟩
  · intro x _ t _
    change HasDerivAt (fun _ => t^2) (K.drdx x * 0) x
    rw [mul_zero]
    exact hasDerivAt_const _ _
  · intro x _ t _
    exact ⟨rfl,rfl⟩
  · intro x _ t ht
    rw [radial_eq K ε x ht]
    exact form_skew _ _ _ _
  · intro x _ t ht
    rw [radial_eq K ε x ht]
    exact form_degenerate _ _ _ _
  · intro x _
    rfl

theorem represented (K : Spin) (he : ε^2 = 1) :
    Represented K slices (radialField K ε) (load K ε 0) :=
  ⟨(bulk K he).toFieldData,fun x _ _ ht => (radial_eq K ε x ht).trans
      (as_loads K ε 0 x (Ioc_subset_Icc_self ht))⟩

theorem null_field_current (K : Spin) (he : ε^2 = 1) (hz : u ∈ openBox) :
    let F := radialField K ε
    fieldSquare (blMetric K u) (F u) = 0 ∧
    normSq (blMetric K u) (current K F u) = 0 ∧ current K F u 1 ≠ 0 := by
  have h := radial_matches K ε
  have hv := velocity_deriv u.2
  have hj : HasDerivAt (J K ε 0) (ε * 2 / K.a) u.2 := by
    apply ((hv.const_mul ε).div_const K.a).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hz.2.1 hz.2.2] with t ht
    exact null_J _ _ ht
  have hn := h.current_norm hz hv hj
  have ha := K.pos.ne'
  have hε : ε ≠ 0 := by intro h0; simp [h0] at he
  refine ⟨(bulk K he).radial_null (fun _ _ => rfl) hz, ?_, ?_⟩
  · rw [hn, div_pow, mul_pow, he, one_mul, sub_self, mul_zero]
  rw [h.current_vector hz hv hj]
  exact div_ne_zero (mul_ne_zero hε (by norm_num : (2:ℝ) ≠ 0)) ha

theorem chart_cancel (K : Spin) (ε : ℝ) (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    pull (K.jacobian ε x) (radialField K ε (x,t)) 1 2 = 0 := by
  have hn := (mul_pos (mul_pos (sq_pos_of_pos hx.1) (K.A_pos hx)) (s_pos ht)).ne'
  rw [radial_eq K ε x ht, tensor, field]
  apply mul_right_cancel₀ hn
  rw [K.cleared hx ht, Cone.residue K ht, null_J _ _ (Ioc_subset_Icc_self ht)]
  change -K.rPlus * (K.Z x t * (ε * (2*t) / K.a - ε * (2*t) / K.a)) = _
  ring

theorem end_iff (K : Spin) (ε η : ℝ) (hz : z = 0 ∨ z = 1) :
    EndCondition K slices (radialField K ε) η z ↔ ε = η := by
  constructor
  · intro h
    have ht := reference_mem
    have hb := h.bounded _ (Ioo_subset_Ioc_self ht)
    have he := ((radial_matches K ε).bounded_iff ht hz η).mp hb
    rw [null_J _ _ (Ioo_subset_Icc_self ht), div_left_inj' K.pos.ne'] at he
    exact mul_right_cancel₀ (mul_pos zero_lt_two ht.1).ne' he
  intro he
  subst η
  refine ⟨regular,fun _ _ => tendsto_const_nhds,fun _ _ => tendsto_const_nhds,?_⟩
  intro t ht
  refine ⟨0,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [chart_cancel K ε hx ht]

theorem one_end (K : Spin) :
    Solution K slices (radialField K 1) ∧
    EndCondition K slices (radialField K 1) 1 1 ∧
    ¬ EndCondition K slices (radialField K 1) (-1) 0 ∧
    Solution K slices (radialField K (-1)) ∧
    EndCondition K slices (radialField K (-1)) (-1) 0 ∧
    ¬ EndCondition K slices (radialField K (-1)) 1 1 := by
  rw [end_iff (z := 1) K _ _ (Or.inr rfl), end_iff (z := 0) K _ _ (Or.inl rfl),
    end_iff (z := 0) K (-1) _ (Or.inl rfl), end_iff (z := 1) K (-1) _ (Or.inr rfl)]
  exact ⟨bulk K (by norm_num),rfl,by norm_num,bulk K (by norm_num),rfl,by norm_num⟩

end Kerr.Cone.Example
