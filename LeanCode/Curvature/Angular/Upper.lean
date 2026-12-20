import Curvature.Angular.Comparison
import Curvature.Angular.Identity
import Curvature.Angular.Positive

/-!
# One-sided angular inequality

Theorem 80.66 (`st:p1-sphere:upper`). The estimate is on the real part of
the integrated signed kernel. Absolute convergence is established separately.
-/

open Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Curvature.Angular

def angularConstant (c C : ℝ) : ℝ := 8 * Real.pi * (1 + C / c)

variable {m : Sphere × Sphere → ℝ} {ρ c C : ℝ}

theorem Admissible.constant_pos (hm : Admissible ρ c C m) : 0 < angularConstant c C := by
  have hc := hm.c_pos
  have hC := hc.trans_le hm.le
  unfold angularConstant
  positivity

theorem Admissible.upper_real (hm : Admissible ρ c C m)
    {X : Sphere → Space} (hX : MemLp X 2 σ) (ht : Tangent X) :
    form (kernel ℝ m) X X ≤ angularConstant c C * lpNorm X 2 σ ^ 2 := by
  let N := approxOrder ρ c C
  have h := (le_abs_self _).trans (hm.comparison hX ht)
  calc
    _ ≤ 4 * Real.pi * (1 + 2 * C / c) * lpNorm X 2 σ ^ 2 + approxForm N X :=
      sub_le_iff_le_add.mp h
    _ ≤ 4 * Real.pi * (1 + 2 * C / c) * lpNorm X 2 σ ^ 2 + 4 * Real.pi * lpNorm X 2 σ ^ 2 :=
      add_le_add le_rfl (approxForm_le N hX ht)
    _ = _ := by unfold angularConstant; ring

/-- The mask and the choice of approximation degree are common to both real fields. -/
theorem Admissible.upper {𝕜 : Type*} [RCLike 𝕜] (hm : Admissible ρ c C m)
    {Z : Sphere → Vec 𝕜} (hz : MemLp Z 2 σ) (ht : Tangent Z) :
    RCLike.re (form (kernel 𝕜 m) Z Z) ≤ angularConstant c C * lpNorm Z 2 σ ^ 2 := by
  obtain ⟨X, Y, hx, htx, hy, hty, he, hn⟩ := hm.split_tangent hz ht
  rw [he, hn, mul_add]
  exact add_le_add (hm.upper_real hx htx) (hm.upper_real hy hty)

/-- Complex component expression. Division by the fourth power gives zero on
the diagonal, even for an arbitrary choice of the mask values there. -/
def signedIntegrand (m : Sphere × Sphere → ℝ) (Z : Sphere → Vec ℂ) (p : Sphere × Sphere) : ℂ :=
  ((-4 * m p / chord p ^ 4 : ℝ) : ℂ) *
    (dot (embed ℂ (diff p)) (Z p.1) * conj (dot (embed ℂ (diff p)) (Z p.2)))

theorem signedIntegrand_eq (m : Sphere × Sphere → ℝ) (Z : Sphere → Vec ℂ) (p : Sphere × Sphere) :
    signedIntegrand m Z p = inner ℂ (kernel ℂ m p (Z p.2)) (Z p.1) := by
  rw [kernel_inner, inner_embed, inner_embed]
  rfl

theorem offDiagonal_integral (m : Sphere × Sphere → ℝ) (Z : Sphere → Vec ℂ) :
    (∫ p in {p | 0 < chord p}, signedIntegrand m Z p ∂pairMeasure) =
      form (kernel ℂ m) Z Z := by
  rw [← integral_indicator (measurableSet_lt measurable_const continuous_chord.measurable)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  by_cases hp : 0 < chord p
  · rw [Set.indicator_of_mem (show p ∈ {p | 0 < chord p} from hp), signedIntegrand_eq]
  · have hd : chord p = 0 := le_antisymm (not_lt.mp hp) (norm_nonneg _)
    rw [Set.indicator_of_notMem (show p ∉ {p | 0 < chord p} from hp)]
    simp [kernel, hd]

/-- **Theorem 80.66** on tangent L² classes, using their measurable
representatives. The off-diagonal integral equals the Hermitian form. -/
theorem one_sided_angular (hm : Admissible ρ c C m) (Z : tangentFields ℂ) :
    Integrable (signedIntegrand m Z.val) pairMeasure ∧
    (∫ p in {p | 0 < chord p}, signedIntegrand m Z.val p ∂pairMeasure) =
      hm.tangentForm ℂ Z Z ∧
    (∫ p in {p | 0 < chord p}, signedIntegrand m Z.val p ∂pairMeasure).re ≤
      8 * Real.pi * (1 + C / c) * ‖Z‖ ^ 2 := by
  have hz := Lp.memLp Z.val
  rw [offDiagonal_integral]
  refine ⟨?_, rfl, ?_⟩
  · simp_rw [show signedIntegrand m Z.val =
      (fun p => inner ℂ (kernel ℂ m p (Z.val p.2)) (Z.val p.1)) from
        funext (signedIntegrand_eq m Z.val)]
    exact hm.integrable_kernel_inner hz hz
  · have hu := hm.upper hz Z.property
    rw [← toReal_eLpNorm hz.1, ← Lp.norm_def] at hu
    exact hu

end Curvature.Angular
