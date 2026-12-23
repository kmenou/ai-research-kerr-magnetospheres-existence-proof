import KerrExtraction.PolarPower
import Mathlib.Analysis.Calculus.Taylor

/-!
# Detecting a finite polar order by a one-sided Taylor theorem

An obstruction at order n+1 follows when a function is little-o of t^n
but its quotient by t^(n+1) diverges. All regularity can be restricted
to an arbitrarily short interval starting at zero.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def Coeff (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : Prop :=
  Tendsto (fun t => f t / t^n) (𝓝[positiveLabels] 0) (𝓝 c)

variable {f : ℝ → ℝ} {n m : ℕ} {c r : ℝ}

theorem tendsto_axis : Tendsto (fun t => t) (𝓝[positiveLabels] 0) (𝓝 (0 : ℝ)) :=
  (tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds

theorem Coeff.lower (hf : Coeff f n c) (hm : m < n) : Coeff f m 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hm
  have h : Tendsto (fun t => t^(k+1)) (𝓝[positiveLabels] 0) (𝓝 (0:ℝ)) := by
    simpa using tendsto_axis.pow (k+1)
  have ht := Tendsto.mul hf h
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := ht.1.ne'
  rw [show m+k+1 = m+(k+1) from Nat.add_assoc m k 1, pow_add]
  field_simp

theorem Coeff.unique {d : ℝ} (hc : Coeff f n c) (hd : Coeff f n d) : c = d := by
  haveI := positive_at_axis
  exact tendsto_nhds_unique hc hd

theorem Slice.Regular.integrated_order {A : Slice} (h : A.Regular) (hc : Coeff A.pt n c) :
    Coeff A.P (n+1) (c / (n+1:ℝ)) := by
  have hg (t : ℝ) (_ : t ∈ interior) :
      HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*t^n) t := by
    simpa using (hasDerivAt_id' t).fun_pow (n+1)
  unfold Coeff at hc ⊢
  rw [positiveLabels, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hc ⊢
  refine HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one (fun _ ht => h.derivative ht) hg
    (h.continuous.mono Ico_subset_Icc_self) (by fun_prop)
    (fun t ht => (mul_pos (by positivity) (pow_pos ht.1 _)).ne') h.axis (by simp) ?_
  exact (hc.div_const (n+1:ℝ)).congr fun t => by rw [div_div, mul_comm (t^n)]

theorem taylor_coeff (hr : 0 < r) (hf : ContDiffOn ℝ (n:WithTop ℕ∞) f (Icc 0 r))
    (hzero : ∀ k < n, iteratedDerivWithin k f (Icc 0 r) 0 = 0) :
    Coeff f n (taylorCoeffWithin f n (Icc 0 r) 0) := by
  have ht : ∀ k ≤ n, ∀ t, taylorWithinEval f k (Icc 0 r) 0 t =
      t^k * taylorCoeffWithin f k (Icc 0 r) 0 := by
    intro k
    induction k with
    | zero =>
      intro _ t
      simp [taylorCoeffWithin]
    | succ k ih =>
      intro hk t
      rw [taylorWithinEval_succ, ih (Nat.le_of_succ_le hk)]
      simp only [taylorCoeffWithin, hzero k hk, smul_eq_mul, mul_zero, zero_add, sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hs : 𝓝[positiveLabels] 0 ≤ 𝓝[Icc 0 r] 0 := by
    rw [positiveLabels, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one, ← nhdsWithin_Ioc_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hp := (Real.taylor_tendsto (convex_Icc 0 r) (left_mem_Icc.mpr hr.le) hf).mono_left hs
  have hh := hp.add_const (taylorCoeffWithin f n (Icc 0 r) 0)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  rw [sub_zero, ht n le_rfl, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ h.1.ne'),
    sub_add_cancel]

/-- Either a Taylor coefficient is detected by order n, or the function
is little-o of t^n from the right. -/
theorem finite_order (hr : 0 < r) (hf : ContDiffOn ℝ (n:WithTop ℕ∞) f (Icc 0 r)) :
    (∃ m ≤ n, ∃ c ≠ 0, Coeff f m c) ∨ Coeff f n 0 := by
  classical
  by_cases he : ∃ m ≤ n, iteratedDerivWithin m f (Icc 0 r) 0 ≠ 0
  · let m := Nat.find he
    have hm : m ≤ n ∧ iteratedDerivWithin m f (Icc 0 r) 0 ≠ 0 := Nat.find_spec he
    have hl : ∀ k < m, iteratedDerivWithin k f (Icc 0 r) 0 = 0 := by
      intro k hk
      by_contra hn
      exact (Nat.find_min he hk) ⟨hk.le.trans hm.1,hn⟩
    refine Or.inl ⟨m,hm.1,_,?_,taylor_coeff hr (hf.of_le (Nat.cast_le.mpr hm.1)) hl⟩
    rw [taylorCoeffWithin, smul_eq_mul]
    exact mul_ne_zero (by positivity) hm.2
  push Not at he
  have ht := taylor_coeff hr hf (fun k hk => he k hk.le)
  simpa only [taylorCoeffWithin, he _ le_rfl, smul_zero] using Or.inr ht

theorem no_next_order (hr : 0 < r) (hc : Coeff f n 0)
    (hd : Tendsto (fun t => f t / t^(n+1)) (𝓝[positiveLabels] 0) atTop) :
    ¬ ContDiffOn ℝ ((n+1:ℕ):WithTop ℕ∞) f (Icc 0 r) := by
  haveI := positive_at_axis
  intro hf
  rcases finite_order hr (n := n+1) hf with ⟨m,hm,c,hn,ht⟩ | h
  · rcases hm.eq_or_lt with rfl | hlt
    · exact not_tendsto_nhds_of_tendsto_atTop hd c ht
    rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl | hlt'
    · exact hn (ht.unique hc)
    exact hn (ht.unique (hc.lower hlt'))
  exact not_tendsto_nhds_of_tendsto_atTop hd 0 h

end Kerr

