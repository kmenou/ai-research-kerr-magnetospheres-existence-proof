import KerrExtraction.Representation
import KerrExtraction.Magnetic

/-!
# The differential part of the stream equation

Convert the time and azimuthal Maxwell currents into two weighted
divergences. The term involving the derivative of Ω is required by the
product rule. All identities remain valid at light surfaces.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def coefficient (K : Spin) (Y : ℝ → Slice) (L : Loads) (z : Point) :=
  K.light (K.radius z.1) z.2 (L.Ω (psi Y z))

def orbitTerm (K : Spin) (Y : ℝ → Slice) (L : Loads) (z : Point) :=
  K.orbit (K.radius z.1) z.2 (L.Ω (psi Y z))

/-- Undivided Boyer–Lindquist stream numerator with radial derivative in r.
The orbit term is −(∂k/∂Ω)/2. -/
def stream (K : Spin) (Y : ℝ → Slice) (L : Loads) (z : Point) :=
  let r := K.radius z.1
  let p := psi Y z
  let k := coefficient K Y L
  K.delta r * dr K (k * psiR Y) z + s z.2 * dt (k * psiT Y) z +
    orbitTerm K Y L z * deriv L.Ω p * K.gradientSq r z.2 (psiR Y z) (psiT Y z) +
    K.sigma r z.2 * L.H p * deriv L.H p

namespace EM

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {F : Tensor} {z : Point}

theorem dr_sub (K : Spin) {f g : Scalar} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dr K (f - g) z = dr K f z - dr K g z := by
  rw [dr, fderiv_sub hf hg, ContinuousLinearMap.sub_apply, sub_div, dr, dr]

theorem dt_sub {f g : Scalar} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dt (f - g) z = dt f z - dt g z := by
  rw [dt, fderiv_sub hf hg, ContinuousLinearMap.sub_apply, dt, dt]

def polSin (z : Point) := s z.2
def polDelta (K : Spin) (z : Point) := K.delta (K.radius z.1)

theorem polSin_diff (z : Point) : DifferentiableAt ℝ polSin z := by
  unfold polSin s
  fun_prop

theorem polDelta_diff (K : Spin) (hz : z ∈ openBox) :
    DifferentiableAt ℝ (polDelta K) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  unfold polDelta Spin.delta Spin.R
  fun_prop

namespace Represented

variable (h : Represented K Y F L)
include h

theorem killing (hz : z ∈ openBox) :
    let G := lifted K F
    let Ω := rotation F z
    let D := K.delta (K.radius z.1)
    let k := coefficient K Y L z
    let w := orbitTerm K Y L z
    s z.2 * G 0 1 z = -w * psiR Y z ∧
    D * G 0 2 z = -w * psiT Y z ∧
    s z.2 * (Ω * G 0 1 z - G 3 1 z) = k * psiR Y z ∧
    D * (Ω * G 0 2 z - G 3 2 z) = k * psiT Y z := by
  simp only [lifted, h.omega_load hz, h.field_at hz]
  exact K.densitize_killing (K.radius_ext hz.1) (Ioo_subset_Ioc_self hz.2) _ _ _ _

theorem radial_flux (hz : z ∈ openBox) :
    dr K (coefficient K Y L * psiR Y) z =
    s z.2 * (rotation F z * dr K (lifted K F 0 1) z - dr K (lifted K F 3 1) z) -
      orbitTerm K Y L z * deriv L.Ω (psi Y z) * psiR Y z ^ 2 := by
  have he : coefficient K Y L * psiR Y =ᶠ[𝓝 z]
      polSin * (rotation F * lifted K F 0 1 - lifted K F 3 1) := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    exact (h.killing hu).2.2.1.symm
  have h₀ := h.lifted_diff hz 0 1
  have h₃ := h.lifted_diff hz 3 1
  have hw := h.rotation_diff hz
  have hr := dr_angular K (f := s) (polSin_diff z)
  change dr K polSin z = 0 at hr
  have hd := dr_mul K (polSin_diff z) ((hw.mul h₀).sub h₃)
  rw [hr, dr_sub K (hw.mul h₀) h₃, dr_mul K hw h₀, (h.omega_derivs hz).1] at hd
  rw [dr, he.fderiv_eq]
  change dr K (polSin * _) z = _
  rw [hd, polSin]
  linear_combination (deriv L.Ω (psi Y z) * psiR Y z) * (h.killing hz).1

theorem angular_flux (hz : z ∈ openBox) :
    dt (coefficient K Y L * psiT Y) z =
    K.delta (K.radius z.1) * (rotation F z * dt (lifted K F 0 2) z -
      dt (lifted K F 3 2) z) -
      orbitTerm K Y L z * deriv L.Ω (psi Y z) * psiT Y z ^ 2 := by
  have he : coefficient K Y L * psiT Y =ᶠ[𝓝 z]
      polDelta K * (rotation F * lifted K F 0 2 - lifted K F 3 2) := by
    filter_upwards [openBox_open.mem_nhds hz] with u hu
    exact (h.killing hu).2.2.2.symm
  have h₀ := h.lifted_diff hz 0 2
  have h₃ := h.lifted_diff hz 3 2
  have hw := h.rotation_diff hz
  have ht := dt_radial (f := fun x => K.delta (K.radius x)) (polDelta_diff K hz)
  change dt (polDelta K) z = 0 at ht
  have hd := dt_mul (polDelta_diff K hz) ((hw.mul h₀).sub h₃)
  rw [ht, dt_sub (hw.mul h₀) h₃, dt_mul hw h₀, (h.omega_derivs hz).2] at hd
  rw [dt, he.fderiv_eq]
  change dt (polDelta K * _) z = _
  rw [hd, polDelta]
  linear_combination (deriv L.Ω (psi Y z) * psiT Y z) * (h.killing hz).2.1

theorem stream_current (hz : z ∈ openBox) :
    stream K Y L z = K.delta (K.radius z.1) * s z.2 *
      (L.Ω (psi Y z) * current K F z 0 - current K F z 3) +
      K.sigma (K.radius z.1) z.2 * L.H (psi Y z) * deriv L.H (psi Y z) := by
  dsimp only [stream]
  rw [h.radial_flux hz, h.angular_flux hz, h.omega_load hz, current_eq, current_eq,
    Spin.gradientSq, Function.comp_apply]
  ring

end Represented
end EM
end Kerr
