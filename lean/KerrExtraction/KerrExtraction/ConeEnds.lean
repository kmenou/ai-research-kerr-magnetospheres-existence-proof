import KerrExtraction.ConeSolution

/-!
# A sign test on the two regular charts

The same computation treats both ends. Boundedness is equivalent to
exact cancellation of the transverse component, for each fixed angle
in the open sector. This also tests the sign of the current directly.
-/

noncomputable section

open Set Filter Topology Kerr.EM

namespace Kerr.Cone

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {x t z ε c : ℝ}

theorem residue (K : Spin) (ht : t ∈ positiveLabels) (x ε v j : ℝ) :
    K.residue ε x t v (K.exceptional t) j = K.Z x t * (j - ε * v / K.a) := by
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  unfold Spin.residue Spin.exceptional Spin.Z Spin.spinTerm Spin.b Spin.d
  have hr := K.rPlus_pos.ne'
  field_simp
  ring

namespace Matches

variable (h : Matches K V J F)
include h

theorem chart_value (hx : x ∈ interior) (ht : t ∈ interior) (ε : ℝ) :
    pull (K.jacobian ε x) (F (x,t)) 1 2 * (x^2 * K.A x * s t) =
      -K.rPlus * (K.Z x t * (J t - ε * V t / K.a)) := by
  have ht' := Ioo_subset_Ioc_self ht
  rw [h (show (x,t) ∈ openBox from ⟨hx,ht⟩), field]
  exact (K.cleared hx ht' _ _ _ _ _).trans (congrArg (fun y => -K.rPlus * y)
    (residue K ht' _ _ _ _))

theorem chart_zero (hx : x ∈ interior) (ht : t ∈ interior) (he : J t = ε * V t / K.a) :
    pull (K.jacobian ε x) (F (x,t)) 1 2 = 0 := by
  have hh := h.chart_value hx ht ε
  rw [he, sub_self, mul_zero, mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right
    (mul_pos (mul_pos (sq_pos_of_pos hx.1) (K.A_pos hx)) (s_pos (Ioo_subset_Ioc_self ht))).ne'

theorem bounded_iff (ht : t ∈ interior) (hz : z = 0 ∨ z = 1) (ε : ℝ) :
    BoundedAtEnd z (fun x => pull (K.jacobian ε x) (F (x,t)) 1 2) ↔
      J t = ε * V t / K.a := by
  constructor
  · intro hb
    have hm : z ∈ labels := hz.elim (fun e => e.symm ▸ zero_label) (fun e => e.symm ▸ wall_mem)
    have hnp := K.noPole_of_bounded hz hb
    have hz' : K.residue ε z t (V t) (K.exceptional t) (J t) = 0 := by
      apply K.residue_zero (t := fun _ => t) (pr := fun _ => 0)
        (pt := fun _ => V t) (Ω := fun _ => K.exceptional t) (H := fun _ => J t)
        hm (fun _ _ => Ioo_subset_Ioc_self ht) tendsto_const_nhds tendsto_const_nhds
          tendsto_const_nhds tendsto_const_nhds
      apply (show Tendsto _ _ _ from hnp).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [h (show (x,t) ∈ openBox from ⟨hx,ht⟩)]
      rfl
    rw [residue K (Ioo_subset_Ioc_self ht)] at hz'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (K.Z_pos _ _).ne')
  intro he
  refine ⟨0,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [h.chart_zero hx ht he, abs_zero, le_refl]

theorem singular (ht : t ∈ interior) (hz : z = 0 ∨ z = 1) (he : ε^2 = 1)
    (hc : SquareLaw K V J c) (hn : c ≠ 0) :
    ¬ BoundedAtEnd z (fun x => pull (K.jacobian ε x) (F (x,t)) 1 2) := by
  rw [h.bounded_iff ht hz]
  intro heq
  have hr := hc t ht
  rw [heq, div_pow, mul_pow, he, one_mul, sub_self] at hr
  exact hn hr.symm

theorem not_both (ht : t ∈ interior) (hv : V t ≠ 0) :
    ¬ (BoundedAtEnd 0 (fun x => pull (K.jacobian (-1) x) (F (x,t)) 1 2) ∧
       BoundedAtEnd 1 (fun x => pull (K.jacobian 1 x) (F (x,t)) 1 2)) := by
  rw [h.bounded_iff ht (Or.inl rfl), h.bounded_iff ht (Or.inr rfl)]
  rintro ⟨ha,hb⟩
  have he := (div_left_inj' K.pos.ne').mp (ha.symm.trans hb)
  exact hv (by linarith)

end Matches
end Kerr.Cone
