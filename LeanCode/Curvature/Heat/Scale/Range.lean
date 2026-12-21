import Curvature.Heat.Scale.Approx
import Curvature.Heat.Scale.Strong

/-!
# The finite interpolation domain is exactly the fractional range

Lemma 49.3(2). For a finite integral use completeness on the
approximate preimages. For a prescribed preimage identify the limit
of the squared costs by strong convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology ComplexOrder InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {a b s t : ℝ}

open Interpolation (c c_pos)
include hi

theorem on_range (hs : s ∈ Ioo (0:ℝ) 1) (x : H) :
    (pair hR hi).size s (power hR (s/2) x) ^ 2 =
      ENNReal.ofReal (c s) * ‖x‖ₑ ^ 2 := by
  have he : (⟪x,c s • x⟫_ℂ).re = c s * ‖x‖^2 := by
    rw [show ⟪x,c s • x⟫_ℂ = c s • ⟪x,x⟫_ℂ from inner_smul_real_right x x _,
      Complex.smul_re,smul_eq_mul]
    exact congrArg (c s * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have ht : Tendsto (D hR s (power hR (s/2) x)) atTop (𝓝 (c s * ‖x‖^2)) := by
    rw [← he]
    rw [show D hR s (power hR (s/2) x) = _ from funext (D_image hR hs x)]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (strong hR hi hs x))
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg x),← ENNReal.ofReal_mul (c_pos hs).le]
  exact tendsto_nhds_unique (cost_limit hR hi _ _) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)

theorem mem_iff (hs : s ∈ Ioo (0:ℝ) 1) (x : H) :
    x ∈ (pair hR hi).finite s ↔ x ∈ (power hR (s/2)).range := by
  rw [Interpolation.Pair.mem_finite,and_iff_right (mem_total _ _ _)]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (approx_cauchy hR hi hs hx)
    have hl := (power hR (s/2)).continuous.continuousAt.tendsto.comp hy
    have hz : power hR (s/2) y = c s • x :=
      tendsto_nhds_unique hl ((strong hR hi hs x).congr'
        (.of_forall fun n => (approx_apply hR hs x n).symm))
    exact ⟨(c s)⁻¹ • y,by
      change power hR (s/2) ((c s)⁻¹ • y) = x
      rw [ContinuousLinearMap.map_smul_of_tower,hz,inv_smul_smul₀ (c_pos hs).ne']⟩
  · rintro ⟨y,rfl⟩
    have ht : (pair hR hi).size s (power hR (s/2) y) ^ 2 < ⊤ := by
      rw [on_range hR hi hs y]
      finiteness
    exact (ENNReal.pow_lt_top_iff.mp ht).resolve_right (by decide)

theorem off_range (hs : s ∈ Ioo (0:ℝ) 1) {x : H}
    (hx : x ∉ (power hR (s/2)).range) : (pair hR hi).size s x = ⊤ := by
  by_contra ht
  exact hx ((mem_iff hR hi hs x).mp ⟨mem_total hR hi _,lt_top_iff_ne_top.mpr ht⟩)

end Curvature.Heat.Scale
