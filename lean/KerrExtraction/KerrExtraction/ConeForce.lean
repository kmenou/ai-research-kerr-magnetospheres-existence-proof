import KerrExtraction.ConeMaxwell

/-!
# Exact conical force law and causal character of the current
-/

noncomputable section

open Set Matrix Kerr.EM

namespace Kerr.Cone

def normSq (g : Mat) (u : Index → ℝ) := ∑ i, ∑ j, u i * g i j * u j

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {z : Point} {v j : ℝ}

theorem killing_norm {r : ℝ} (hr : 0 < r) (t : ℝ) :
    K.gTT r t * K.R r ^ 2 + 2 * K.gTφ r t * K.a * K.R r + K.gφφ r t * K.a^2 =
      -K.delta r * K.sigma r t := by
  have hh := K.light_formula hr t (K.a / K.R r)
  have hσ := (K.sigma_pos hr t).ne'
  have hR := (K.R_pos r).ne'
  rw [Spin.light, mul_div_cancel₀ _ hR, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, show 1 - K.a * (K.a / K.R r) * s t = K.sigma r t / K.R r by
      rw [Spin.sigma]; field_simp] at hh
  field_simp at hh
  linarith

theorem vector_norm (K : Spin) (hz : z ∈ openBox) (v j : ℝ) :
    normSq (blMetric K z) ![timeCoeff K z.1 * v,j,0,axialCoeff K z.1 * v] =
      K.sigma (K.radius z.1) z.2 / K.delta (K.radius z.1) * (j^2 - v^2 / K.a^2) := by
  have hr := K.radius_pos (Ioo_subset_Ioc_self hz.1)
  have hn := (K.delta_pos (K.radius_ext hz.1)).ne'
  have ha := K.pos.ne'
  simp [normSq, blMetric, Spin.metric, circular, Fin.sum_univ_four, timeCoeff, axialCoeff]
  field_simp
  linear_combination v^2 * killing_norm (K := K) hr z.2

theorem contracted (K : Spin) (hz : z ∈ openBox) (w h v j : ℝ) (i : Index) :
    let r := K.radius z.1
    let t := z.2
    let A := K.field r t 0 w (K.exceptional t) h
    let c : Index → ℝ := ![timeCoeff K z.1 * v, j, 0, axialCoeff K z.1 * v]
    (∑ l, A i l * c l) =
      if i = 2 then K.sigma r t / (K.delta r * s t) * (w*v/K.a^2 - h*j) else 0 := by
  have hn := (K.delta_pos (K.radius_ext hz.1)).ne'
  have hs := (s_pos (Ioo_subset_Ioc_self hz.2)).ne'
  have ha := K.pos.ne'
  fin_cases i <;> simp [Spin.field, form_entries, timeCoeff, axialCoeff, Fin.sum_univ_four,
    Spin.exceptional, Spin.sigma]
  field_simp
  ring

namespace Matches

variable (h : Matches K V J F)
include h

theorem force_iff (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) :
    ForceFreeAt K F z ↔ V z.2 * v / K.a^2 = J z.2 * j := by
  have he (i : Index) : (∑ l, F z i l * current K F z l) =
      if i = 2 then K.sigma (K.radius z.1) z.2 / (K.delta (K.radius z.1) * s z.2) *
        (V z.2 * v / K.a^2 - J z.2 * j) else 0 := by
    rw [h hz, h.current_vector hz hv hj]
    exact contracted K hz _ _ _ _ i
  have hn := (div_pos (K.sigma_pos (K.radius_pos (Ioo_subset_Ioc_self hz.1)) z.2)
    (mul_pos (K.delta_pos (K.radius_ext hz.1)) (s_pos (Ioo_subset_Ioc_self hz.2)))).ne'
  constructor
  · intro hf
    have h₂ := he 2
    rw [hf 2, if_pos rfl] at h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₂.symm).resolve_left hn)
  intro hc i
  rw [he i,hc,sub_self,mul_zero,ite_self]

theorem current_norm (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) :
    normSq (blMetric K z) (current K F z) =
      K.sigma (K.radius z.1) z.2 / K.delta (K.radius z.1) * (j^2 - v^2 / K.a^2) := by
  rw [h.current_vector hz hv hj]
  exact vector_norm K hz v j

theorem force_derivative (hz : z ∈ openBox) (hv : HasDerivAt V v z.2)
    (hj : HasDerivAt J j z.2) :
    ForceFreeAt K F z ↔ HasDerivAt (fun t => J t^2 - V t^2 / K.a^2) 0 z.2 := by
  have hd := (hj.fun_pow 2).fun_sub ((hv.fun_pow 2).div_const (K.a^2))
  rw [h.force_iff hz hv hj]
  constructor
  · intro he
    convert hd using 1
    linear_combination 2 * he
  intro hb
  have he := hd.unique hb
  linear_combination -he/2

end Matches
end Kerr.Cone
