import KerrExtraction.MaxwellPower

/-!
# Current normalization and local conservation

The derivative of H gives the densitized Maxwell current. When that
current is interval integrable, its integral over a cap is 2πH. The
local conservation laws hold directly in the open box without any
integrability of this derivative at the endpoints.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace Kerr.EM

variable {K : Spin} {Y : ℝ → Slice} {F : Tensor} {x p : ℝ} {z : Point}

def currentRing (K : Spin) (F : Tensor) (x t : ℝ) :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), current K F (x,t) 1

def capCurrent (K : Spin) (Y : ℝ → Slice) (F : Tensor) (x p : ℝ) :=
  ∫ t in (0 : ℝ)..((Y x).angle p), currentRing K F x t

theorem Solution.current_derivative (h : Solution K Y F) (hx : x ∈ interior)
    {t : ℝ} (ht : t ∈ interior) :
    HasDerivAt (fun u => 2 * Real.pi * poloidal K F (x,u)) (currentRing K F x t) t := by
  have hz : (x,t) ∈ openBox := ⟨hx,ht⟩
  rw [currentRing, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    (h.current_orbit hz).1]
  exact (dt_deriv (h.poloidal_diff hz)).const_mul _

theorem Solution.cap_current (h : Solution K Y F) (hx : x ∈ interior)
    (hp : p ∈ positiveLabels)
    (hi : IntervalIntegrable (currentRing K F x) volume 0 ((Y x).angle p)) :
    capCurrent K Y F x p = 2 * Real.pi * (loads K Y F).H p := by
  have hs := h.slices x hx
  have ht := hs.angle_positive hp
  have hc : ContinuousOn (fun u => 2 * Real.pi * poloidal K F (x,u))
      (Icc 0 ((Y x).angle p)) :=
    continuousOn_const.mul ((h.poloidal_continuous hx).mono
      (fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩))
  have hz : poloidal K F (x,0) = 0 := by simp [poloidal, s]
  rw [capCurrent, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hc
    (fun _ hu => h.current_derivative hx ⟨hu.1, hu.2.trans_le ht.2⟩) hi,
    h.poloidal_eq hx ht, hs.label_angle (Ioc_subset_Icc_self hp), hz, mul_zero, sub_zero]

theorem Magnetosphere.cap_current_neg (h : Magnetosphere K Y F) (hx : x ∈ interior)
    (hp : p ∈ positiveLabels)
    (hi : IntervalIntegrable (currentRing K F x) volume 0 ((Y x).angle p)) :
    capCurrent K Y F x p < 0 := by
  rw [h.cap_current hx hp hi]
  exact mul_neg_of_pos_of_neg turn_pos (h.signed.current_neg hp)

def radialEnergy (K : Spin) (F : Tensor) (z : Point) :=
  energyCurrent (blMetric K z) (F z) 1

def polarEnergy (K : Spin) (F : Tensor) (z : Point) :=
  energyCurrent (blMetric K z) (F z) 2

def radialTorque (K : Spin) (F : Tensor) (z : Point) :=
  axialCurrent (blMetric K z) (F z) 1

def polarTorque (K : Spin) (F : Tensor) (z : Point) :=
  axialCurrent (blMetric K z) (F z) 2

theorem dr_congr {u v : Scalar} (K : Spin) (hz : z ∈ openBox) (he : EqOn u v openBox) :
    dr K u z = dr K v z := by
  rw [dr, dr, (he.eventuallyEq_of_mem (openBox_open.mem_nhds hz)).fderiv_eq]

theorem dt_congr {u v : Scalar} (hz : z ∈ openBox) (he : EqOn u v openBox) :
    dt u z = dt v z := by
  rw [dt, dt, (he.eventuallyEq_of_mem (openBox_open.mem_nhds hz)).fderiv_eq]

theorem dr_neg (K : Spin) (f : Scalar) (z : Point) : dr K (-f) z = -dr K f z := by
  rw [dr, fderiv_neg, ContinuousLinearMap.neg_apply, neg_div, dr]

namespace Solution

variable (h : Solution K Y F)
include h

theorem currents_at (hz : z ∈ openBox) :
    radialEnergy K F z = -(rotation F z * poloidal K F z * F z 2 3) ∧
    polarEnergy K F z = rotation F z * poloidal K F z * F z 1 3 ∧
    radialTorque K F z = -(poloidal K F z * F z 2 3) ∧
    polarTorque K F z = poloidal K F z * F z 1 3 := by
  obtain ⟨x,t⟩ := z
  have hx := hz.1
  have ht := Ioo_subset_Ioc_self hz.2
  obtain ⟨hr,hv⟩ := h.potential x hx t (Ioo_subset_Icc_self hz.2)
  have he := K.currents (K.radius_ext hx) ht ((Y x).pr t) ((Y x).pt t)
    (rotation F (x,t)) (poloidal K F (x,t))
  unfold radialEnergy polarEnergy radialTorque polarTorque
  simp only [blMetric, hr, hv]
  have ha := h.field_eq hx ht
  rw [← ha] at he
  simpa only [neg_mul] using he

/-- Conservation for either current is a product rule and the homogeneous
curl identity, provided that the multiplier is constant on flux surfaces. -/
theorem conservation {f R T : Scalar} (hz : z ∈ openBox) (hf : DifferentiableAt ℝ f z)
    (hj : AlongFlux K Y f) (hR : EqOn R (-(f * component F 2 3)) openBox)
    (hT : EqOn T (f * component F 1 3) openBox) :
    DifferentiableAt ℝ R z ∧ DifferentiableAt ℝ T z ∧ dr K R z + dt T z = 0 := by
  have hr := h.differentiable _ hz 1 3
  have ht := h.differentiable _ hz 2 3
  refine ⟨(hf.mul ht).neg.congr_of_eventuallyEq
    (hR.eventuallyEq_of_mem (openBox_open.mem_nhds hz)),
    (hf.mul hr).congr_of_eventuallyEq (hT.eventuallyEq_of_mem (openBox_open.mem_nhds hz)), ?_⟩
  rw [dr_congr K hz hR, dt_congr hz hT, dr_neg, dr_mul K hf ht, dt_mul hf hr, h.curl_flux hz]
  have he := hj _ hz
  obtain ⟨h1,h2⟩ := h.potential _ hz.1 _ (Ioo_subset_Icc_self hz.2)
  rw [← h1, ← h2] at he
  change component F 2 3 z * dr K f z = component F 1 3 z * dt f z at he
  rw [he, neg_add_cancel]

theorem product_parallel : AlongFlux K Y (rotation F * poloidal K F) := by
  intro z hz
  have hw := h.rotation_diff hz
  have hh := h.poloidal_diff hz
  rw [dr_mul K hw hh, dt_mul hw hh]
  linear_combination rotation F z * h.poloidal_parallel z hz +
    poloidal K F z * h.rotation_parallel z hz

theorem local_energy (hz : z ∈ openBox) :
    DifferentiableAt ℝ (radialEnergy K F) z ∧ DifferentiableAt ℝ (polarEnergy K F) z ∧
    dr K (radialEnergy K F) z + dt (polarEnergy K F) z = 0 :=
  h.conservation hz ((h.rotation_diff hz).mul (h.poloidal_diff hz)) h.product_parallel
    (fun _ hu => (h.currents_at hu).1) (fun _ hu => (h.currents_at hu).2.1)

theorem local_torque (hz : z ∈ openBox) :
    DifferentiableAt ℝ (radialTorque K F) z ∧ DifferentiableAt ℝ (polarTorque K F) z ∧
    dr K (radialTorque K F) z + dt (polarTorque K F) z = 0 :=
  h.conservation hz (h.poloidal_diff hz) h.poloidal_parallel
    (fun _ hu => (h.currents_at hu).2.2.1) (fun _ hu => (h.currents_at hu).2.2.2)

end Solution
end Kerr.EM

