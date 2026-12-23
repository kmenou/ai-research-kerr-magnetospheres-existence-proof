import KerrExtraction.ConeEnds

/-!
# Closed-form sector example with P = t²

The two loads are Ω(p) = 1 / (a √p (2 − √p)) and
H(p) = ε √(c + 4p/a²), with ε² = 1. For c > 0 this gives a
magnetically dominated field with timelike current on the open box.
For c = 0 the field and the current are null.
-/

noncomputable section

open Set Filter Topology Kerr.EM

namespace Kerr.Cone.Example

def profile : Slice := ⟨fun t => t^2, fun _ => 0, fun t => 2*t⟩
def slices : ℝ → Slice := fun _ => profile
def omega (K : Spin) (p : ℝ) := 1 / (K.a * Real.sqrt p * (2 - Real.sqrt p))
def currentFn (K : Spin) (ε c p : ℝ) := ε * Real.sqrt (c + 4*p/K.a^2)
def load (K : Spin) (ε c : ℝ) : Loads := ⟨omega K, currentFn K ε c⟩
def J (K : Spin) (ε c : ℝ) (t : ℝ) := currentFn K ε c (t^2)
def tensor (K : Spin) (ε c : ℝ) := field K profile.pt (J K ε c)

theorem regular : profile.Regular where
  axis := by simp [profile]
  wall := by simp [profile]
  angular t _ := by
    have he : HasDerivAt profile.P (profile.pt t) t := by
      simpa [profile] using (hasDerivAt_id' t).fun_pow 2
    exact he.hasDerivWithinAt
  continuous_pt := continuousOn_const.mul continuousOn_id
  pt_pos _ ht := mul_pos zero_lt_two ht.1

theorem velocity_deriv (t : ℝ) : HasDerivAt profile.pt 2 t := by
  simpa [profile] using (hasDerivAt_id' t).const_mul (2:ℝ)

variable {K : Spin} {ε c t x : ℝ} {z : Point}

theorem omega_at (K : Spin) (ht : t ∈ labels) : omega K (t^2) = K.exceptional t := by
  rw [omega, Real.sqrt_sq ht.1, Spin.exceptional, s, mul_assoc]

theorem as_loads (K : Spin) (ε c x : ℝ) (ht : t ∈ labels) :
    tensor K ε c (x,t) = profile.F K (load K ε c) (K.radius x) t := by
  simp only [tensor, field, Slice.F, load, profile, omega_at K ht, J]

theorem real_current (K : Spin) (hc : 0 ≤ c) (ht : t ∈ positiveLabels) :
    0 < c + 4*t^2/K.a^2 :=
  add_pos_of_nonneg_of_pos hc (div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1))
    (sq_pos_of_pos K.pos))

theorem current_diff (K : Spin) (ε : ℝ) (hc : 0 ≤ c) (ht : t ∈ interior) :
    DifferentiableAt ℝ (J K ε c) t := by
  have he : DifferentiableAt ℝ (fun u => c + 4*u^2/K.a^2) t := by fun_prop
  exact (differentiableAt_const ε).mul
    (he.sqrt (real_current K hc (Ioo_subset_Ioc_self ht)).ne')

theorem law (K : Spin) (he : ε^2 = 1) (hc : 0 ≤ c) :
    SquareLaw K profile.pt (J K ε c) c := by
  intro t ht
  rw [J, currentFn, mul_pow, he, one_mul, Real.sq_sqrt
    (real_current K hc (Ioo_subset_Ioc_self ht)).le]
  change _ - (2*t)^2 / K.a^2 = c
  ring

theorem solution (K : Spin) (he : ε^2 = 1) (hc : 0 ≤ c) : Exact K (tensor K ε c) :=
  ((self_matches K profile.pt (J K ε c)).exact_iff
    (fun t _ => (velocity_deriv t).differentiableAt)
    (fun _ ht => current_diff K ε hc ht)).mpr ⟨c,law K he hc⟩

theorem timelike (K : Spin) (he : ε^2 = 1) (hc : 0 < c) (hz : z ∈ openBox) :
    let F := tensor K ε c
    0 < fieldSquare (blMetric K z) (F z) ∧
    normSq (blMetric K z) (current K F z) < 0 ∧
    current K F z 0 ≠ 0 := by
  have h := self_matches K profile.pt (J K ε c)
  have hf := (solution K he hc.le).force_free _ hz
  have hj := (current_diff K ε hc.le hz.2).hasDerivAt
  have ht := h.magnetic_timelike hz (velocity_deriv _) hj hf (law K he hc.le) hc (by norm_num)
  refine ⟨ht.1,ht.2,?_⟩
  dsimp only [tensor]
  rw [h.current_vector hz (velocity_deriv _) hj]
  change timeCoeff K z.1 * 2 ≠ 0
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (K.R_pos _).ne')
    (mul_ne_zero K.pos.ne' (K.delta_pos (K.radius_ext hz.1)).ne')) (by norm_num)

theorem both_singular (K : Spin) (he : ε^2 = 1) (hc : 0 < c) (ht : t ∈ interior) :
    let F := tensor K ε c
    (¬ BoundedAtEnd 0 (fun x => pull (K.jacobian (-1) x) (F (x,t)) 1 2)) ∧
    (¬ BoundedAtEnd 1 (fun x => pull (K.jacobian 1 x) (F (x,t)) 1 2)) := by
  have h := self_matches K profile.pt (J K ε c)
  exact ⟨h.singular ht (Or.inl rfl) (by norm_num) (law K he hc.le) hc.ne',
    h.singular ht (Or.inr rfl) (by norm_num) (law K he hc.le) hc.ne'⟩

end Kerr.Cone.Example
