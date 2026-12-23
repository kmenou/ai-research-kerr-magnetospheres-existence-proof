import KerrExtraction.RadialSign
import KerrExtraction.MaxwellPower

/-!
# Direct component test for the exceptional conical family

Here V = ∂P/∂t and J = H(P(t)). The rotation is 1/(a s) on the open
angular sector. This section allows singular axes. Its statements are
local equations on the open box only.
-/

noncomputable section

open Set Matrix Filter Topology

namespace Kerr.Cone

def field (K : Spin) (V J : ℝ → ℝ) (z : Point) :=
  K.field (K.radius z.1) z.2 0 (V z.2) (K.exceptional z.2) (J z.2)

def Matches (K : Spin) (V J : ℝ → ℝ) (F : Tensor) :=
  EqOn F (field K V J) openBox

theorem self_matches (K : Spin) (V J : ℝ → ℝ) : Matches K V J (field K V J) := fun _ _ => rfl

variable {K : Spin} {F : Tensor} {V J : ℝ → ℝ} {z : Point}

theorem killed {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ positiveLabels) (v j : ℝ) :
    let G := K.densitize r t (K.field r t 0 v (K.exceptional t) j)
    G 0 1 = 0 ∧ G 3 1 = 0 ∧
    G 0 2 = -(K.R r) / (K.a * K.delta r) * v ∧ G 3 2 = -1 / K.delta r * v := by
  let G := K.densitize r t (K.field r t 0 v (K.exceptional t) j)
  have h₀ := K.rPlus_pos.trans hr
  obtain ⟨hr₀,ht₀,hr₃,ht₃⟩ := K.densitize_killing hr ht 0 v (K.exceptional t) j
  have hs := (s_pos ht).ne'
  have ha := K.pos.ne'
  have hΔ := (K.delta_pos hr).ne'
  have he : G 0 1 = 0 := (mul_eq_zero.mp (hr₀.trans (mul_zero _))).resolve_left hs
  have he' : G 3 1 = 0 := by
    have hh := (mul_eq_zero.mp (hr₃.trans (mul_zero _))).resolve_left hs
    change K.exceptional t * G 0 1 - G 3 1 = 0 at hh
    simpa [he] using hh
  have hv : G 0 2 = -K.R r / (K.a * K.delta r) * v := by
    apply mul_left_cancel₀ hΔ
    rw [ht₀, K.orbit_exceptional h₀ ht]
    field_simp
  refine ⟨he,he',hv,?_⟩
  change K.delta r * (K.exceptional t * G 0 2 - G 3 2) = _ at ht₃
  rw [hv, K.light_exceptional h₀ ht, Spin.exceptional, Spin.sigma] at ht₃
  change G 3 2 = _
  apply mul_left_cancel₀ hΔ
  have hh : K.delta r * (1 / (K.a * s t) * (-K.R r / (K.a * K.delta r) * v)) -
      (-(K.R r - K.a^2*s t) / (K.a^2 * s t) * v) = K.delta r * (-1 / K.delta r * v) := by
    field_simp
    ring
  linarith only [ht₃,hh]

theorem orbit_entries {r t : ℝ} (hr : K.rPlus < r) (ht : t ∈ positiveLabels) (v j : ℝ) :
    let G := K.densitize r t (K.field r t 0 v (K.exceptional t) j)
    G 1 1 = 0 ∧ G 2 1 = -j ∧ G 1 2 = j ∧ G 2 2 = 0 := by
  have hn := (K.sigma_pos (K.rPlus_pos.trans hr) t).ne'
  obtain ⟨ha,hb,hc,hd⟩ := K.raised_orbit hr ht 0 v (K.exceptional t) j
  simp only [Spin.densitize, K.volume_factor hr ht, Matrix.smul_apply, smul_eq_mul,
    ha,hb,hc,hd, mul_zero, mul_neg, mul_div_cancel₀ _ hn, and_self]

namespace Matches

variable (h : Matches K V J F)
include h

theorem skew (hz : z ∈ openBox) : (F z)ᵀ = -F z := by
  rw [h hz]
  exact form_skew _ _ _ _

theorem degenerate (hz : z ∈ openBox) : pfaffian4 (F z) = 0 := by
  rw [h hz]
  exact form_degenerate _ _ _ _

theorem invariant (hz : z ∈ openBox) :
    K.delta (K.radius z.1) * s z.2 * fieldSquare (EM.blMetric K z) (F z) / 2 =
      J z.2 ^ 2 - V z.2 ^ 2 / K.a^2 := by
  have ht := Ioo_subset_Ioc_self hz.2
  have hx := K.radius_pos (Ioo_subset_Ioc_self hz.1)
  apply mul_left_cancel₀ (K.sigma_pos hx z.2).ne'
  rw [h hz, field, EM.blMetric, ← mul_div_assoc, ← mul_assoc, ← mul_assoc,
    K.field_invariant (K.radius_ext hz.1) ht, K.light_exceptional hx ht, Spin.gradientSq]
  have ha := K.pos.ne'
  have hs := (s_pos ht).ne'
  field_simp
  ring

end Matches
end Kerr.Cone
