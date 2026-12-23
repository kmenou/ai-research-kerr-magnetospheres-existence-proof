import KerrExtraction.Stream

/-!
# Derivatives of the light coefficient

The partial derivatives of k at fixed Ω differ from its derivatives
along the field by an explicit multiple of ∇P. This calculation also
proves differentiability of the fluxes in the divergence equation.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

def frozen (K : Spin) (Ω : ℝ) (u : Point) := K.light (K.radius u.1) u.2 Ω

def secantLight (K : Spin) (f : Scalar) (Ω : ℝ) (u : Point) :=
  2 * K.gTφ (K.radius u.1) u.2 + (f u + Ω) * K.gφφ (K.radius u.1) u.2

theorem light_difference (K : Spin) (Y : ℝ → Slice) (L : Loads) (Ω : ℝ) :
    coefficient K Y L = frozen K Ω -
      (L.Ω ∘ psi Y - fun _ => Ω) * secantLight K (L.Ω ∘ psi Y) Ω := by
  funext u
  simp only [coefficient, frozen, Spin.light, Pi.sub_apply, Pi.mul_apply,
    secantLight, Function.comp_apply]
  ring

theorem secant_self (K : Spin) (Y : ℝ → Slice) (L : Loads) (z : Point) :
    secantLight K (L.Ω ∘ psi Y) (L.Ω (psi Y z)) z = 2 * orbitTerm K Y L z := by
  unfold secantLight orbitTerm Spin.orbit
  simp only [Function.comp_apply]
  ring

namespace EM

variable {K : Spin} {Y : ℝ → Slice} {L : Loads} {F : Tensor} {z : Point}

theorem time_coeffs (K : Spin) (hz : z ∈ openBox) :
    DifferentiableAt ℝ (fun u : Point => K.gTT (K.radius u.1) u.2) z ∧
    DifferentiableAt ℝ (fun u : Point => K.gTφ (K.radius u.1) u.2) z ∧
    DifferentiableAt ℝ (fun u : Point => K.gφφ (K.radius u.1) u.2) z := by
  have hr : DifferentiableAt ℝ (fun u : Point => K.radius u.1) z :=
    (K.radius_deriv hz.1.1).differentiableAt.comp z differentiableAt_fst
  have hs := polSin_diff z
  unfold polSin at hs
  have hR : DifferentiableAt ℝ (fun u : Point => K.R (K.radius u.1)) z := by
    unfold Spin.R
    fun_prop
  have hσ := sigma_diff K hz
  have hn := (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2).ne'
  unfold Spin.gTT Spin.gTφ Spin.gφφ
  simp only [div_eq_mul_inv]
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := exact hn)

theorem frozen_diff (K : Spin) (hz : z ∈ openBox) (Ω : ℝ) :
    DifferentiableAt ℝ (frozen K Ω) z := by
  obtain ⟨ha,hb,hc⟩ := time_coeffs K hz
  unfold frozen Spin.light
  fun_prop

theorem secant_diff (K : Spin) (hz : z ∈ openBox) {f : Scalar}
    (hf : DifferentiableAt ℝ f z) (Ω : ℝ) : DifferentiableAt ℝ (secantLight K f Ω) z := by
  obtain ⟨_,hb,hc⟩ := time_coeffs K hz
  exact ((differentiableAt_const _).mul hb).add ((hf.add (differentiableAt_const _)).mul hc)

namespace Represented

variable (h : Represented K Y F L)
include h

theorem coefficient_diff (hz : z ∈ openBox) : DifferentiableAt ℝ (coefficient K Y L) z := by
  have hp : psi Y z ∈ interior := (h.slices _ hz.1).open_image hz.2
  have hw := (h.loads_diff hp).1.comp z (h.chart.differential hz).differentiableAt
  rw [light_difference K Y L 0]
  exact (frozen_diff K hz _).sub ((hw.sub (differentiableAt_const _)).mul (secant_diff K hz hw 0))

theorem stream_derivs (hz : z ∈ openBox) :
    DifferentiableAt ℝ (coefficient K Y L * psiR Y) z ∧
    DifferentiableAt ℝ (coefficient K Y L * psiT Y) z :=
  ⟨(h.coefficient_diff hz).mul (h.grad_diff hz).1, (h.coefficient_diff hz).mul (h.grad_diff hz).2⟩

theorem light_derivs (hz : z ∈ openBox) :
    let k := coefficient K Y L
    let k₀ := frozen K (L.Ω (psi Y z))
    let w := 2 * orbitTerm K Y L z * deriv L.Ω (psi Y z)
    dr K k z = dr K k₀ z - w * psiR Y z ∧
      dt k z = dt k₀ z - w * psiT Y z := by
  let Ω := L.Ω (psi Y z)
  let f := L.Ω ∘ psi Y
  let C : Scalar := fun _ => Ω
  have hg : f =ᶠ[𝓝 z] rotation F :=
    (openBox_open.eventually_mem hz).mono fun _ hu => (h.omega_load hu).symm
  have hf : DifferentiableAt ℝ f z := hg.differentiableAt_iff.mpr (h.rotation_diff hz)
  have hc : DifferentiableAt ℝ C z := differentiableAt_const _
  have hs := secant_diff K hz hf Ω
  have h₀ := frozen_diff K hz Ω
  have hr : dr K C z = 0 := by simp [dr,C]
  have ht : dt C z = 0 := by simp [dt,C]
  have he : (f - C) z = 0 := sub_self _
  have hrf : dr K f z = deriv L.Ω (psi Y z) * psiR Y z := by
    rw [dr, hg.fderiv_eq]
    exact (h.omega_derivs hz).1
  have htf : dt f z = deriv L.Ω (psi Y z) * psiT Y z := by
    rw [dt, hg.fderiv_eq]
    exact (h.omega_derivs hz).2
  have hv : secantLight K f Ω z = 2 * orbitTerm K Y L z := secant_self K Y L z
  dsimp only
  rw [light_difference K Y L Ω,
    dr_sub K h₀ ((hf.sub hc).mul hs), dt_sub h₀ ((hf.sub hc).mul hs),
    dr_mul K (hf.sub hc) hs, dt_mul (hf.sub hc) hs,
    dr_sub K hf hc, dt_sub hf hc, hr, ht, he, hrf, htf, hv]
  constructor <;> ring

end Represented
end EM
end Kerr
