import KerrExtraction.Transport
import KerrExtraction.Stress

/-!
# Stationary axisymmetric Maxwell and force-free equations

F is a covariant antisymmetric field in Boyer–Lindquist components, sampled
as a function of (x,t). Index order is T, r, t, φ. The two Killing derivatives
are zero by stationarity and axisymmetry. We take J^i = ∇_j F^{ij}.
The common volume factor multiplying J in the force law is nonzero.
-/

noncomputable section

open Set Filter Topology Matrix

namespace Kerr

abbrev Tensor := Point → Mat

namespace Spin

def densitize (K : Spin) (r t : ℝ) (F : Mat) : Mat :=
  Real.sqrt (-(K.metric r t).det) • raiseBoth (K.metric r t) F

theorem densitize_orbit (K : Spin) {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ positiveLabels)
    {F : Mat} (hf : Fᵀ = -F) :
    let G := K.densitize r t F
    let H := K.delta r * s t / K.sigma r t * F 1 2
    G 1 1 = 0 ∧ G 1 2 = H ∧ G 2 1 = -H ∧ G 2 2 = 0 := by
  have hs (i j : Index) : F j i = -F i j := congrArg (fun A : Mat => A i j) hf
  have h11 : F 1 1 = 0 := by linarith [hs 1 1]
  have h22 : F 2 2 = 0 := by linarith [hs 2 2]
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  simp only [densitize, K.volume_factor hr ht, Matrix.smul_apply, smul_eq_mul, raiseBoth,
    K.inv_metric hr ht, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  simp [circular, h11, h22, hs 1 2]
  constructor <;> field_simp

end Spin

namespace EM

def component (F : Tensor) (i j : Index) (z : Point) := F z i j

def lifted (K : Spin) (F : Tensor) (i j : Index) (z : Point) :=
  K.densitize (K.radius z.1) z.2 (F z) i j

def partialBL (K : Spin) (i : Index) (f : Scalar) (z : Point) :=
  if i = 1 then dr K f z else if i = 2 then dt f z else 0

def exteriorDerivative (K : Spin) (F : Tensor) (z : Point) (i j k : Index) :=
  partialBL K i (component F j k) z + partialBL K j (component F k i) z +
    partialBL K k (component F i j) z

def ClosedAt (K : Spin) (F : Tensor) (z : Point) : Prop :=
  ∀ i j k, exteriorDerivative K F z i j k = 0

/-- Densitized Maxwell four-current. -/
def current (K : Spin) (F : Tensor) (z : Point) (i : Index) :=
  ∑ j, partialBL K j (lifted K F i j) z

def ForceFreeAt (K : Spin) (F : Tensor) (z : Point) : Prop :=
  ∀ i, (∑ j, F z i j * current K F z j) = 0

/-- The candidate rotation rate at a spacetime point. -/
def rotation (F : Tensor) (z : Point) := F z 0 2 / F z 2 3

/-- The candidate current function at a spacetime point. -/
def poloidal (K : Spin) (F : Tensor) (z : Point) :=
  K.delta (K.radius z.1) * s z.2 / K.sigma (K.radius z.1) z.2 * F z 1 2

/-- Field data in the open exterior. The potential gives the magnetic flux.
The regularity at t = 0 sets the azimuthal electric field to zero there.
No label dependence of rotation or current is assumed. -/
structure FieldData (K : Spin) (Y : ℝ → Slice) (F : Tensor) : Prop where
  slices : ∀ x ∈ interior, (Y x).Regular
  radial : ∀ x ∈ interior, ∀ t ∈ interior,
    HasDerivAt (fun y => (Y y).P t) (K.drdx x * (Y x).pr t) x
  potential : ∀ x ∈ interior, ∀ t ∈ labels,
    F (x,t) 1 3 = (Y x).pr t ∧ F (x,t) 2 3 = (Y x).pt t
  differentiable : ∀ z ∈ openBox, ∀ i j, DifferentiableAt ℝ (component F i j) z
  angular : ∀ x ∈ interior, ∀ i j, ContinuousOn (fun t => F (x,t) i j) labels
  skew : ∀ x ∈ interior, ∀ t ∈ positiveLabels, (F (x,t))ᵀ = -F (x,t)
  degenerate : ∀ x ∈ interior, ∀ t ∈ positiveLabels, pfaffian4 (F (x,t)) = 0
  axis : ∀ x ∈ interior, F (x,0) 0 3 = 0

/-- The equations hold on the open box. The wall is reached by continuity. -/
structure Solution (K : Spin) (Y : ℝ → Slice) (F : Tensor) : Prop extends FieldData K Y F where
  closed : ∀ z ∈ openBox, ClosedAt K F z
  force_free : ∀ z ∈ openBox, ForceFreeAt K F z

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {z : Point} {x t : ℝ}

theorem partial_zero (K : Spin) (f : Scalar) (z : Point) : partialBL K 0 f z = 0 := by
  simp [partialBL]

theorem partial_one (K : Spin) (f : Scalar) (z : Point) : partialBL K 1 f z = dr K f z := by
  simp [partialBL]

theorem partial_two (K : Spin) (f : Scalar) (z : Point) : partialBL K 2 f z = dt f z := by
  simp [partialBL]

theorem partial_three (K : Spin) (f : Scalar) (z : Point) : partialBL K 3 f z = 0 := by
  simp [partialBL]

theorem current_eq (K : Spin) (F : Tensor) (z : Point) (i : Index) :
    current K F z i = dr K (lifted K F i 1) z + dt (lifted K F i 2) z := by
  rw [current, Fin.sum_univ_four, partial_zero, partial_one, partial_two,
    partial_three, zero_add, add_zero]

theorem scalar_div {f g : Scalar} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hn : g z ≠ 0) :
    DifferentiableAt ℝ (fun u => f u / g u) z := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

namespace FieldData

variable (h : FieldData K Y F)
include h

theorem chart : FluxChart K Y where
  regular := h.slices
  radial := h.radial
  joint_pt := by
    intro z hz
    apply (h.differentiable z hz 2 3).continuousAt.congr
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    exact (h.potential _ hu.1 _ (Ioo_subset_Icc_self hu.2)).2

theorem positive (hx : x ∈ interior) (ht : t ∈ positiveLabels) : 0 < F (x,t) 2 3 := by
  rw [(h.potential x hx t (Ioc_subset_Icc_self ht)).2]
  exact (h.slices x hx).pt_pos t ht

theorem skew_at (hx : x ∈ interior) (ht : t ∈ positiveLabels) (i j : Index) :
    F (x,t) j i = -F (x,t) i j :=
  congrArg (fun A : Mat => A i j) (h.skew _ hx _ ht)

theorem diagonal (hx : x ∈ interior) (ht : t ∈ positiveLabels) (i : Index) :
    F (x,t) i i = 0 := by linarith [h.skew_at hx ht i i]

theorem lift_orbit (hz : z ∈ openBox) :
    lifted K F 1 1 z = 0 ∧ lifted K F 1 2 z = poloidal K F z ∧
    lifted K F 2 1 z = -poloidal K F z ∧ lifted K F 2 2 z = 0 :=
  K.densitize_orbit (K.radius_ext hz.1) (Ioo_subset_Ioc_self hz.2)
    (h.skew _ hz.1 _ (Ioo_subset_Ioc_self hz.2))

theorem rotation_diff (hz : z ∈ openBox) : DifferentiableAt ℝ (rotation F) z := by
  have hn : component F 2 3 z ≠ 0 := (h.positive hz.1 (Ioo_subset_Ioc_self hz.2)).ne'
  exact scalar_div (h.differentiable _ hz 0 2) (h.differentiable _ hz 2 3) hn

theorem poloidal_diff (hz : z ∈ openBox) :
    DifferentiableAt ℝ (poloidal K F) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  have hσ := (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2).ne'
  have hu : DifferentiableAt ℝ (fun u : Point => K.delta (K.radius u.1) * s u.2) z := by
    unfold Spin.delta Spin.R s
    fun_prop
  have hv : DifferentiableAt ℝ (fun u : Point => K.sigma (K.radius u.1) u.2) z := by
    unfold Spin.sigma Spin.R s
    fun_prop
  exact (scalar_div hu hv hσ).mul (h.differentiable _ hz 1 2)

end FieldData
end EM
end Kerr

