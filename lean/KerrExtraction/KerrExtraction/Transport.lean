import KerrExtraction.MovingAngle

/-!
# First integrals of the magnetic flux surfaces

Functions are given in (x,t) on the open box. Partial derivatives in r use
the actual derivative of r = r₊/x. A vanishing Jacobian with the flux map
implies one common function of the flux label across the entire exterior.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

abbrev Scalar := Point → ℝ

def dr (K : Spin) (f : Scalar) (z : Point) :=
  fderiv ℝ f z (1,0) / K.drdx z.1

def dt (f : Scalar) (z : Point) := fderiv ℝ f z (0,1)

theorem dr_mul (K : Spin) {f g : Scalar} {z : Point}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dr K (f * g) z = f z * dr K g z + g z * dr K f z := by
  rw [dr, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dr]
  ring

theorem dt_mul {f g : Scalar} {z : Point}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dt (f * g) z = f z * dt g z + g z * dt f z := by
  rw [dt, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dt]

theorem Spin.drdx_ne (K : Spin) {x : ℝ} (hx : x ∈ interior) : K.drdx x ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr K.rPlus_pos.ne') (pow_ne_zero _ hx.1.ne')

theorem openBox_open : IsOpen openBox := isOpen_Ioo.prod isOpen_Ioo

theorem const_on_interior {f : ℝ → ℝ} (hf : ∀ x ∈ interior, HasDerivAt f 0 x)
    {a b : ℝ} (ha : a ∈ interior) (hb : b ∈ interior) : f a = f b := by
  have inc : ∀ x ∈ interior, ∀ y ∈ interior, x < y → f x = f y := by
    intro x hx y hy he
    have hs : Icc x y ⊆ interior :=
      fun _ hu => ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
    obtain ⟨_, _, eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) he
      (fun _ hu => (hf _ (hs hu)).continuousAt.continuousWithinAt)
      (fun _ hu => hf _ (hs (Ioo_subset_Icc_self hu)))
    rw [eq_div_iff (sub_pos.mpr he).ne', zero_mul] at eq
    exact (sub_eq_zero.mp eq.symm).symm
  rcases lt_trichotomy a b with he | he | he
  · exact inc a ha b hb he
  · exact congrArg f he
  · exact (inc b hb a ha he).symm

/-- Extend a pointwise identity to either endpoint by relative continuity. -/
theorem extend_from_interior {f g : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ labels) (hf : ContinuousWithinAt f interior z)
    (hg : ContinuousWithinAt g interior z) (he : EqOn f g interior) :
    f z = g z := by
  haveI := radial_neBot' hz
  refine tendsto_nhds_unique_of_eventuallyEq hf hg ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact he hp
where
  radial_neBot' {z : ℝ} (hz : z ∈ labels) : (𝓝[interior] z).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, interior, closure_Ioo zero_ne_one]
    exact hz

/-- Consistent angular and radial first derivatives of p = Aφ. -/
structure FluxChart (K : Spin) (Y : ℝ → Slice) : Prop where
  regular : ∀ x ∈ interior, (Y x).Regular
  radial : ∀ x ∈ interior, ∀ t ∈ interior,
    HasDerivAt (fun y => (Y y).P t) (K.drdx x * (Y x).pr t) x
  joint_pt : ∀ z ∈ openBox, ContinuousAt (fun y : Point => (Y y.1).pt y.2) z

def AlongFlux (K : Spin) (Y : ℝ → Slice) (f : Scalar) : Prop :=
  ∀ z ∈ openBox, (Y z.1).pt z.2 * dr K f z = (Y z.1).pr z.2 * dt f z

def onLabel (Y : ℝ → Slice) (f : Scalar) (p x : ℝ) := f (x,(Y x).angle p)

def reference : ℝ := 1 / 2

theorem reference_mem : reference ∈ interior := by unfold reference interior; norm_num

def profile (Y : ℝ → Slice) (f : Scalar) (p : ℝ) := onLabel Y f p reference

variable {K : Spin} {Y : ℝ → Slice} {f : Scalar} {x t p : ℝ}

namespace FluxChart

variable (h : FluxChart K Y)
include h

theorem continuous_ray (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    ContinuousAt (fun y => (Y y).P t) x := by
  rcases ht.2.eq_or_lt with h₁ | h₁
  · subst t
    apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (h.regular y hy).wall.symm
  exact (h.radial x hx t ⟨ht.1, h₁⟩).continuousAt

theorem angle_derivative (hx : x ∈ interior) (hp : p ∈ interior) :
    let t := (Y x).angle p
    HasDerivAt (fun y => (Y y).angle p)
      (-(K.drdx x * (Y x).pr t) / (Y x).pt t) x := by
  have ht := (h.regular x hx).angle_open hp
  exact moving_angle_deriv hx hp h.regular (fun _ hu => h.continuous_ray hx hu)
    (h.joint_pt _ ⟨hx, ht⟩) (h.radial x hx _ ht)

theorem zero_derivative (hf : ∀ z ∈ openBox, DifferentiableAt ℝ f z)
    (hj : AlongFlux K Y f) (hx : x ∈ interior) (hp : p ∈ interior) :
    HasDerivAt (onLabel Y f p) 0 x := by
  let a := (Y x).angle p
  let r := -(K.drdx x * (Y x).pr a) / (Y x).pt a
  have ha : a ∈ interior := (h.regular _ hx).angle_open hp
  have hpt := ((h.regular _ hx).pt_pos _ (Ioo_subset_Ioc_self ha)).ne'
  have hr := K.drdx_ne hx
  have hz : (x,a) ∈ openBox := ⟨hx, ha⟩
  have hd : HasDerivAt (fun y => (y,(Y y).angle p)) (1,r) x :=
    (hasDerivAt_id' x).prodMk (h.angle_derivative hx hp)
  have hv := (hf _ hz).hasFDerivAt.comp_hasDerivAt x (l := f)
    (f := fun y => (y,(Y y).angle p)) hd
  have hc := hj _ hz
  change (Y x).pt a * (fderiv ℝ f (x,a) (1,0) / K.drdx x) =
    (Y x).pr a * fderiv ℝ f (x,a) (0,1) at hc
  have eq : fderiv ℝ f (x,a) (1,r) = 0 := by
    rw [show (1,r) = ((1,0) : Point) + r • ((0,1) : Point) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
    unfold r
    field_simp at hc ⊢
    linarith only [hc]
  rw [eq] at hv
  exact hv

theorem onLabel_eq (hf : ∀ z ∈ openBox, DifferentiableAt ℝ f z)
    (hj : AlongFlux K Y f) (hx : x ∈ interior) (hp : p ∈ interior) :
    onLabel Y f p x = profile Y f p :=
  const_on_interior (fun _ hu => h.zero_derivative hf hj hu hp) hx reference_mem

theorem profile_continuous (hc : ContinuousOn (fun t => f (reference,t)) labels) :
    ContinuousOn (profile Y f) labels :=
  hc.comp (h.regular _ reference_mem).angle_continuous
    (fun _ hp => (h.regular _ reference_mem).angle_mem hp)

theorem factors (hf : ∀ z ∈ openBox, DifferentiableAt ℝ f z)
    (hj : AlongFlux K Y f)
    (hc : ∀ x ∈ interior, ContinuousOn (fun t => f (x,t)) positiveLabels)
    (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    f (x,t) = profile Y f ((Y x).P t) := by
  have hy := h.regular _ hx
  have hu : ∀ x ∈ interior, ContinuousOn (fun p => onLabel Y f p x) positiveLabels := by
    intro y hyy
    have hr := h.regular _ hyy
    exact (hc y hyy).comp (hr.angle_continuous.mono Ioc_subset_Icc_self)
      (fun _ hp => hr.angle_positive hp)
  have hp := hy.positive ht
  have he := extend_from_interior (Ioc_subset_Icc_self hp)
    ((hu _ hx _ hp).mono Ioo_subset_Ioc_self)
    ((hu _ reference_mem _ hp).mono Ioo_subset_Ioc_self)
    (fun _ hp' => h.onLabel_eq hf hj hx hp')
  unfold onLabel at he
  rw [hy.angle_label (Ioc_subset_Icc_self ht)] at he
  exact he

end FluxChart

end Kerr

