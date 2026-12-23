import KerrExtraction.ExampleLimits
import KerrExtraction.LogLaw

/-!
# Uniform control of the example away from the pole

The test family is jointly smooth through the ends on every closed
positive-angle band. At the horizon we control the quotient J/(1−x)
by a uniform bound on the partial derivative of J.
-/

noncomputable section

open Set Filter Topology

namespace Kerr.Example

variable (K : Spin) {x t : ℝ}

def jPair (K : Spin) (u : ℝ × ℝ) := J K u.1 u.2

def jPrime (K : Spin) (u : ℝ × ℝ) := fderiv ℝ (jPair K) u (1, 0)

structure Joint (K : Spin) (x t : ℝ) : Prop where
  flux : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => P u.1 u.2) (x,t)
  angular : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => v u.1 u.2) (x,t)
  future : ContDiffAt ℝ 1 (jPair K) (x,t)
  outgoing : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => N K u.1 u.2) (x,t)

theorem joint (hx : x ∈ labels) (ht : t ∈ positiveLabels) : Joint K x t := by
  have ht' := Ioc_subset_Icc_self ht
  have hb := (bot_pos_at_end hx ht).ne'
  have hn := (top_pos hx ht').ne'
  have hf : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => top u.1 u.2) (x,t) := by unfold top; fun_prop
  have hg : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => bot u.1 u.2) (x,t) := by unfold bot; fun_prop
  have hl : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => logR u.1 u.2) (x,t) :=
    (hf.div hg hb).log (div_ne_zero hn hb)
  have hs : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => s u.2) (x,t) := by unfold s; fun_prop
  have hc : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => c u.2) (x,t) := by
    unfold c
    fun_prop (disch := exact (cs_pos t).ne')
  have hct : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => cT u.2) (x,t) := by
    unfold cT
    fun_prop (disch := exact pow_ne_zero _ (cs_pos t).ne')
  have hh : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => h u.1 u.2) (x,t) := by unfold h; fun_prop
  have hht : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => hT u.1 u.2) (x,t) := by
    unfold hT
    fun_prop (disch := first | exact hb | exact hn)
  have hk : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => k u.1) (x,t) := by unfold k; fun_prop
  have he : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => den u.1 u.2) (x,t) := by unfold den; fun_prop
  have hd := (den_pos hx ht' (bot_pos_at_end hx ht)).ne'
  have hd' := pow_ne_zero 2 hd
  have ha : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => G u.1 u.2) (x,t) := by
    unfold G
    fun_prop (disch := exact hd)
  have hw : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => W u.1 u.2) (x,t) := by
    unfold W
    fun_prop (disch := exact hd')
  have hu : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => U u.1 u.2) (x,t) := by unfold U; fun_prop
  have hv : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => v u.1 u.2) (x,t) := by
    unfold v
    fun_prop (disch := exact hd')
  have hz : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => K.Z u.1 u.2) (x,t) := by
    unfold Spin.Z Spin.B
    fun_prop
  have hC : ContDiffAt ℝ 1 (fun u : ℝ × ℝ => C K u.1 u.2) (x,t) := by unfold C; fun_prop
  refine ⟨?_, hv, ?_, ?_⟩
  · unfold P
    fun_prop (disch := exact hd)
  · unfold jPair J M
    fun_prop
  · unfold N
    fun_prop

theorem jPrime_continuous (hx : x ∈ labels) (ht : t ∈ positiveLabels) :
    ContinuousAt (jPrime K) (x,t) := by
  have hc := ((joint K hx ht).future.fderiv_right (m := 0) (by simp)).continuousAt
  exact hc.clm_apply continuousAt_const

theorem jPrime_deriv (hx : x ∈ labels) (ht : t ∈ positiveLabels) :
    HasDerivAt (fun z => J K z t) (jPrime K (x,t)) x :=
  ((joint K hx ht).future.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt x
    (f := fun z : ℝ => (z, t)) (l := jPair K) ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

end Kerr.Example

