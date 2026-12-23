import KerrExtraction.MovingRemainder
import KerrExtraction.Quantile

/-!
# Direct radial variation of the angular flux

At the double ends one can recover the radial derivative at each fixed
positive angle. The horizon derivative is strictly positive in x on the
open angular interval for every extremal solution satisfying the bounds.
-/

noncomputable section

open Set Filter Topology

namespace Kerr

variable {K : Spin} {Y : ℝ → Slice} {z t p : ℝ}

theorem recover_ray (he : DoubleEnd K z) (hy : ∀ x ∈ labels, (Y x).Regular)
    (ht : t ∈ positiveLabels)
    (hg : Tendsto (fun x => (Y x).P t) (𝓝[interior] z) (𝓝 ((Y z).P t))) {d : ℝ}
    (hd : HasDerivWithinAt (fun x => DLine K Y z ((Y x).P t)) d labels z) :
    HasDerivWithinAt (fun x => (Y x).P t)
      ((Y z).pt t * (d / (1 / s t - K.betac z))) labels z := by
  let g := fun x => (Y x).P t
  let u := fun x => (Y z).angle (g x)
  have hz := hy z he.mem
  have hp := Ioc_subset_Icc_self ht
  have hu : u z = t := hz.angle_label hp
  have hm : MapsTo g labels labels := fun _ hx => (hy _ hx).maps hp
  have hf : Tendsto g (𝓝[interior] z) (𝓝[labels] (g z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hm (Ioo_subset_Icc_self hx)
  have hc : Tendsto u (𝓝[interior] z) (𝓝 (u z)) :=
    (hz.angle_continuous _ (hm he.mem)).tendsto.comp hf
  have ht' : u z ∈ positiveLabels := hu.symm ▸ ht
  have hd' := inverse_polar_variation (β := fun _ => K.betac z) he hc ht' (polar_deriv_pos K z ht').ne'
    (hasDerivAt_const z (K.betac z)) hd
  rw [zero_mul, sub_zero, hu] at hd'
  have hp' := hz.angular _ (Ioc_subset_Icc_self ht')
  have hf' := hp'.comp z hd' (fun _ hx => hz.angle_mem (hm hx))
  rw [hu] at hf'
  exact hf'.congr_of_mem (fun _ hx => (hz.label_angle (hm hx)).symm) he.mem

theorem DLine_nonpos (K : Spin) (h : (Y z).Regular) (hp : p ∈ positiveLabels) :
    DLine K Y z p ≤ 0 := by
  have hl := (polar_mono K z).monotoneOn (h.angle_positive hp) wall_label (h.angle_positive hp).2
  have hw : polarPotential (K.betac z) 1 = 0 := by norm_num [polarPotential]
  rw [hw] at hl
  exact hl

theorem angleSpeed_neg (K : Spin) (ho : (Y 0).Regular) (hi : (Y 1).Regular)
    (hp : p ∈ interior) : angleSpeed K Y p < 0 := by
  have hp' := Ioo_subset_Ioc_self hp
  have hs : endSum K Y p ≤ 0 := add_nonpos (DLine_nonpos K ho hp') (DLine_nonpos K hi hp')
  apply div_neg_of_neg_of_pos _ (polar_deriv_pos K 1 (hi.angle_positive hp'))
  exact sub_neg.mpr (hs.trans_lt (mul_pos (by norm_num) (sub_pos.mpr (hi.angle_open hp).2)))

def horizonFluxDerivative (Y : ℝ → Slice) (t : ℝ) :=
  derivWithin (fun x => (Y x).P t) labels 1

namespace EM.Magnetosphere

variable {F : Tensor} (h : Magnetosphere K Y F)
include h

theorem infinity_flux (hc : Bands K F (-1) 0) (ht : t ∈ positiveLabels) :
    HasDerivWithinAt (fun x => (Y x).P t) 0 labels 0 := by
  have he : DoubleEnd K 0 := Or.inl rfl
  have hb := fun p hp => h.band zero_label h.infinity hc (p := p) hp
  have hf := h.infinity.flux t ht
  have hd := moving_potential he h.all_slices h.signed h.loads_at_positive.2
    (fun _ hp => defect_outer h.signed hp) hb ht hf K.radialRate_deriv_zero (K.betac_deriv 0)
  simpa only [mul_zero, zero_div, zero_mul, sub_zero] using
    recover_ray he h.all_slices ht hf hd

theorem extremal_flux (ha : K.a = 1) (hc : Bands K F 1 1) (ht : t ∈ positiveLabels) :
    HasDerivWithinAt (fun x => (Y x).P t)
      (- (Y 1).pt t * angleSpeed K Y ((Y 1).P t)) labels 1 := by
  have hb := K.b_eq_one_iff.mpr ha
  have he : DoubleEnd K 1 := Or.inr ⟨rfl, hb⟩
  have hu := fun p hp => h.band wall_mem h.horizon hc (p := p) hp
  have hf := h.horizon.flux t ht
  have hβ : HasDerivAt K.betac (1/2) 1 := by
    convert K.betac_deriv 1 using 1
    rw [Spin.B_one, hb]
    norm_num
  have hd := moving_potential he h.all_slices h.signed h.loads_at_positive.2
    (fun _ hp => defect_inner h.signed hp) hu ht hf (K.radialRate_deriv_extreme hb) hβ
  convert recover_ray he h.all_slices ht hf hd using 1
  rw [angleSpeed, h.horizon.regular.angle_label (Ioc_subset_Icc_self ht), one_mul,
    div_self K.omegaH_pos.ne', one_mul]
  ring

theorem flux_speed (ha : K.a = 1) (hc : Bands K F 1 1) (ht : t ∈ positiveLabels) :
    horizonFluxDerivative Y t = - (Y 1).pt t * angleSpeed K Y ((Y 1).P t) :=
  (h.extremal_flux ha hc ht).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 wall_mem)

/-- Each open polar cap has strictly more flux at x=1 than at sufficiently
nearby exterior points on the same ray. The neighborhood can depend on t. -/
theorem concentration (ha : K.a = 1) (hc : Bands K F 1 1) (ht : t ∈ interior) :
    0 < horizonFluxDerivative Y t ∧
    ∀ᶠ x in 𝓝[interior] 1, (Y x).P t < (Y 1).P t := by
  have ht' := Ioo_subset_Ioc_self ht
  have he : DoubleEnd K 1 := Or.inr ⟨rfl, K.b_eq_one_iff.mpr ha⟩
  have hs := angleSpeed_neg K h.infinity.regular h.horizon.regular
    (h.horizon.regular.open_image ht)
  have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos (h.horizon.regular.pt_pos _ ht')) hs
  refine ⟨by rw [h.flux_speed ha hc ht']; exact hp, ?_⟩
  have hd := (hasDerivWithinAt_iff_tendsto_slope.mp
    (h.extremal_flux ha hc ht')).mono_left (nhdsWithin_mono _ he.interior_subset)
  filter_upwards [hd.eventually_const_lt hp, self_mem_nhdsWithin] with x hx hmem
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hmem.2), zero_mul] at hx
  exact sub_neg.mp hx

end EM.Magnetosphere
end Kerr

