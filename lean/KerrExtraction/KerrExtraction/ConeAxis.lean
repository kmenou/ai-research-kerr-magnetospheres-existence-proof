import KerrExtraction.ConeExample

/-!
# The axis separates the conical branches

On a sphere of fixed exterior radius a bounded F_rt is impossible for a
nonzero separation constant. The zero-constant fields below do have a
continuous extension in angular components.
-/

noncomputable section

open Set Filter Topology Matrix Kerr.EM

namespace Kerr.Cone

theorem axis_obstruction {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {x : ℝ}
    (h : Matches K V J F) (hx : x ∈ interior)
    (hc : ContinuousWithinAt J interior 0) (hn : J 0 ≠ 0) :
    ¬ BoundedAtEnd 0 (fun t => F (x,t) 1 2) := by
  rintro ⟨C,hb⟩
  have hs : Tendsto s (𝓝[interior] 0) (𝓝 0) := by
    have hu : Continuous s := continuous_id.mul (continuous_const.sub continuous_id)
    simpa [s] using hu.continuousWithinAt (s := interior) (x := 0) |>.tendsto
  have h₀ := bdd_le_mul_tendsto_zero' C hb hs
  let r := K.radius x
  have hσ : Continuous (K.sigma r) := by unfold Spin.sigma s; fun_prop
  have ht := ((hσ.continuousWithinAt (s := interior) (x := 0)).tendsto.mul hc.tendsto).div_const
    (K.delta r)
  haveI := radial_neBot zero_label
  have he : K.sigma r 0 * J 0 / K.delta r = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq ht h₀ ?_
    filter_upwards [self_mem_nhdsWithin] with t hmem
    have hs' := (s_pos (Ioo_subset_Ioc_self hmem)).ne'
    rw [h (show (x,t) ∈ openBox from ⟨hx,hmem⟩), field, Spin.field, form_entries]
    change K.sigma r t * J t / K.delta r = K.sigma r t * J t / (K.delta r * s t) * s t
    rw [← div_div, div_mul_cancel₀ _ hs']
  exact div_ne_zero (mul_ne_zero
    (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hx)) 0).ne' hn)
      (K.delta_pos (K.radius_ext hx)).ne' he

namespace Example

variable {K : Spin} {ε c x t : ℝ} {z : Point}

theorem polar_singular (K : Spin) (he : ε^2 = 1) (hc : 0 < c) (hx : x ∈ interior) :
    ¬ BoundedAtEnd 0 (fun t => tensor K ε c (x,t) 1 2) := by
  have hn : ε ≠ 0 := by intro h; simp [h] at he
  apply axis_obstruction (self_matches K profile.pt (J K ε c)) hx
  · have hh : Continuous (J K ε c) := by unfold J currentFn; fun_prop
    exact hh.continuousWithinAt
  simpa [J, currentFn] using mul_ne_zero hn (Real.sqrt_pos.mpr hc).ne'

theorem null_J (K : Spin) (ε : ℝ) (ht : t ∈ labels) : J K ε 0 t = ε * (2*t) / K.a := by
  have he : 4*t^2/K.a^2 = (2*t/K.a)^2 := by rw [div_pow, mul_pow]; ring
  rw [J, currentFn, zero_add, he, Real.sqrt_sq (div_nonneg (mul_nonneg
    zero_le_two ht.1) K.pos.le), ← mul_div_assoc]

def electric (K : Spin) (t : ℝ) := 2 / (K.a * (2 - t))
def toroidal (K : Spin) (ε x t : ℝ) :=
  ε * K.sigma (K.radius x) t * electric K t / K.delta (K.radius x)

/-- A continuous angular extension of the c = 0 field. -/
def radialField (K : Spin) (ε : ℝ) (z : Point) : Mat :=
  let t := z.2
  let u := toroidal K ε z.1 t
  let e := electric K t
  !![0,0,e,0;
     0,0,u,0;
     -e,-u,0,2*t;
     0,0,-(2*t),0]

theorem radial_eq (K : Spin) (ε x : ℝ) (ht : t ∈ positiveLabels) :
    radialField K ε (x,t) = tensor K ε 0 (x,t) := by
  have ha := K.pos.ne'
  have hn := ht.1.ne'
  have h₂ : 0 < 2-t := by linarith [ht.2]
  have he : K.exceptional t * (2*t) = electric K t := by
    rw [Spin.exceptional,electric,s]
    field_simp
  have hu : K.sigma (K.radius x) t * J K ε 0 t / (K.delta (K.radius x) * s t) =
      toroidal K ε x t := by
    rw [null_J _ _ (Ioc_subset_Icc_self ht), toroidal, electric, s]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    field_simp
  simp only [radialField, tensor, field, Spin.field, form_entries, profile, he, hu,
    mul_zero, neg_zero, neg_mul]

theorem radial_matches (K : Spin) (ε : ℝ) : Matches K profile.pt (J K ε 0) (radialField K ε) :=
  fun _ hu => radial_eq K ε _ (Ioo_subset_Ioc_self hu.2)

theorem radial_continuous (K : Spin) (ε x : ℝ) (i j : Index) :
    ContinuousOn (fun t => radialField K ε (x,t) i j) labels := by
  have he : ContinuousOn (electric K) labels :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht => (mul_pos K.pos (by linarith [ht.2] : 0 < 2-t)).ne')
  have hσ : Continuous (K.sigma (K.radius x)) := by unfold Spin.sigma s; fun_prop
  have hu : ContinuousOn (toroidal K ε x) labels :=
    ((continuousOn_const.mul hσ.continuousOn).mul he).div_const _
  fin_cases i <;> fin_cases j <;> simp [radialField] <;>
    first | exact he | exact hu | fun_prop

end Example
end Kerr.Cone
