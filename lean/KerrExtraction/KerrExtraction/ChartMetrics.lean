import KerrExtraction.NullMetric

/-!
# Kerr in the regular charts

The chart used at the horizon retains r. At infinity use x = r₊/r and
the conformally rescaled metric x²g. In both cases we compute the regular
components by pulling back the Boyer–Lindquist metric in the open exterior.
-/

noncomputable section

open Matrix Set Filter Topology

namespace Kerr

theorem pull_circular {A B C F G u v D E : ℝ}
    (h₁ : A*u+B*v = D) (h₂ : B*u+C*v = E) (h₃ : F+u*D+v*E = 0) :
    pull !![1,u,0,0; 0,1,0,0; 0,0,1,0; 0,v,0,1] (circular A B C F G) =
      shiftedBlock A B C D E G := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pull, Matrix.mul_apply, Fin.sum_univ_four,
    circular, shiftedBlock]
  · linear_combination h₁
  · linear_combination h₁
  · linear_combination h₃ + u*h₁ + v*h₂
  · linear_combination h₂
  · linear_combination h₂

theorem pull_block (A B C D E G u v : ℝ) :
    v • pull (radialScale u) (shiftedBlock A B C D E G) =
      shiftedBlock (v*A) (v*B) (v*C) (v*u*D) (v*u*E) (v*G) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pull, Matrix.mul_apply, Fin.sum_univ_four, radialScale, shiftedBlock] <;> ring

namespace Spin

variable (K : Spin)

def nullChart (ε r t : ℝ) : Mat :=
  shiftedBlock (K.gTT r t) (K.gTφ r t) (K.gφφ r t) ε (-ε*K.a*s t) (K.sigma r t / s t)

theorem shift_metric {r ε : ℝ} (hr : K.rPlus < r) (t : ℝ) (he : ε^2 = 1) :
    pull (K.shift ε r) (K.metric r t) = K.nullChart ε r t := by
  have hσ := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  have hΔ := (K.delta_pos hr).ne'
  apply pull_circular
  · unfold gTT gTφ
    field_simp
    unfold sigma delta
    ring
  · unfold gTφ gφφ
    field_simp
    unfold sigma delta
    ring
  · field_simp
    unfold sigma
    ring_nf
    rw [he]
    ring

/-- The formula extends through r = r₊ for t > 0. -/
theorem nullChart_continuous {r : ℝ} (hr : 0 < r) (ε t : ℝ) (i j : Index) :
    ContinuousAt (fun y => K.nullChart ε y t i j) r := by
  have hσ : Continuous (fun y => K.sigma y t) := by unfold sigma R; fun_prop
  have hn := (K.sigma_pos hr t).ne'
  have ha : ContinuousAt (fun y => K.gTT y t) r := by unfold gTT; fun_prop (disch := exact hn)
  have hb : ContinuousAt (fun y => K.gTφ y t) r := by unfold gTφ; fun_prop (disch := exact hn)
  have hc : ContinuousAt (fun y => K.gφφ y t) r := by
    unfold gφφ R
    fun_prop (disch := exact hn)
  have hg : ContinuousAt (fun y => K.sigma y t / s t) r := hσ.continuousAt.div_const _
  fin_cases i <;> fin_cases j <;> simp only [nullChart, shiftedBlock, Matrix.of_apply]
  all_goals first | exact ha | exact hb | exact hc | exact hg | exact continuousAt_const

def horizonMetric (t : ℝ) := K.nullChart 1 K.rPlus t

theorem horizonMetric_eq (t : ℝ) :
    K.horizonMetric t = nullMetric K.omegaH (s t * K.R K.rPlus ^ 2 / K.sigma K.rPlus t)
      1 (-K.a*s t) (K.sigma K.rPlus t / s t) := by
  have hσ := (K.sigma_pos K.rPlus_pos t).ne'
  have hr := (K.R_pos K.rPlus).ne'
  unfold horizonMetric nullChart nullMetric gTT gTφ gφφ
  rw [omegaH_eq]
  congr 1
  all_goals try simp only [neg_mul, one_mul]; done
  all_goals field_simp
  all_goals simp only [sigma, K.R_horizon]
  all_goals ring

def conformalMetric (x t : ℝ) :=
  shiftedBlock (x^2 * (-1 + 2*x/(K.rPlus * K.Z x t)))
    (-2*K.a*x^3*s t/(K.rPlus * K.Z x t))
    (s t * (K.rPlus^2 * K.B x + 2*K.a^2*x^3*s t/(K.rPlus * K.Z x t)))
    K.rPlus (-K.rPlus*K.a*s t) (K.rPlus^2 * K.Z x t / s t)

theorem outgoing_metric {x t : ℝ} (hx : x ∈ interior) (ht : t ∈ positiveLabels) :
    x^2 • pull (K.jacobian (-1) x) (K.metric (K.radius x) t) = K.conformalMetric x t := by
  rw [jacobian, pull_mul, K.shift_metric (K.radius_ext hx) t (by norm_num),
    nullChart, pull_block]
  unfold conformalMetric gTT gTφ gφφ
  rw [K.scale_sigma hx.1, K.scale_R hx.1]
  have hr := K.rPlus_pos.ne'
  have hn := hx.1.ne'
  have hz := (K.Z_pos x t).ne'
  have hs := (s_pos ht).ne'
  unfold radius drdx
  congr 1 <;> field_simp

theorem conformalMetric_continuous (t : ℝ) (i j : Index) :
    Continuous (fun x => K.conformalMetric x t i j) := by
  have hb : Continuous K.B := by unfold B; fun_prop
  have hz : Continuous (fun x => K.Z x t) := by unfold Z; fun_prop
  have hn : ∀ x, K.rPlus * K.Z x t ≠ 0 :=
    fun x => (mul_pos K.rPlus_pos (K.Z_pos x t)).ne'
  fin_cases i <;> fin_cases j <;> simp [conformalMetric, shiftedBlock]
  all_goals fun_prop (disch := exact hn)

def infinityMetric (t : ℝ) := K.conformalMetric 0 t

theorem infinityMetric_eq (t : ℝ) :
    K.infinityMetric t = nullMetric 0 (s t*K.rPlus^2) K.rPlus (-K.rPlus*K.a*s t)
      (K.rPlus^2 / s t) := by
  simp [infinityMetric, conformalMetric, nullMetric, Z]

end Spin
end Kerr

