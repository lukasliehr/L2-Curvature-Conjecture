import Curvature.Hilbert.Background
import Curvature.Recovery.Lengths

/-!
# Background results for spatial recovery

Remark `st:a25-spatial-recovery:background`. For the extended seminorms `e_p` of a measure space the
remark lists Hölder's inequality for two real functions with extended exponents, which is
`Hilbert.extended_holder`, the identity for powers of the pointwise norm, and the triangle
inequality for finite families of Euclidean arrays. The estimates for finite products and the
interpolation in the real norms are `length_products`, `combination_bound` and
`array_interpolation` in `Recovery.Lengths`.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_eq)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `e_p(|F|^a) = e_{pa}(F)^a` for real `a > 0` and every `p` in `[0,∞]`. -/
theorem length_power {E : Type*} [NormedAddCommGroup E] (F : X → E) {a : ℝ} (ha : 0 < a)
    (p : ℝ≥0∞) : eLpNorm (fun x => ‖F x‖ ^ a) p μ = eLpNorm F (p * ENNReal.ofReal a) μ ^ a :=
  eLpNorm_norm_rpow F ha

/-- `e_p(∑ U_i) ≤ ∑ e_p(U_i)` for a finite family of Euclidean arrays and `1 ≤ p ≤ ∞`. -/
theorem array_sum {ι κ : Type*} [Fintype κ] (s : Finset ι) {U : ι → X → κ → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hU : ∀ i ∈ s, AEStronglyMeasurable (U i) μ) :
    eLpNorm (fun x => arrayNorm (∑ i ∈ s, U i x)) p μ ≤
      ∑ i ∈ s, eLpNorm (fun x => arrayNorm (U i x)) p μ := by
  let V (i : ι) (x : X) : EuclideanSpace ℝ κ := WithLp.toLp 2 (U i x)
  have hV (i : ι) (hi : i ∈ s) : AEStronglyMeasurable (V i) μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (hU i hi)
  have h₁ (i : ι) : eLpNorm (fun x => arrayNorm (U i x)) p μ = eLpNorm (V i) p μ := by
    simp only [arrayNorm_eq]
    exact eLpNorm_norm (V i)
  have h₂ : eLpNorm (fun x => arrayNorm (∑ i ∈ s, U i x)) p μ = eLpNorm (∑ i ∈ s, V i) p μ := by
    simp only [arrayNorm_eq]
    rw [← eLpNorm_norm (∑ i ∈ s, V i)]
    refine congrArg (eLpNorm · p μ) (funext fun x => congrArg norm ?_)
    rw [Finset.sum_apply]
    exact map_sum (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm (fun i => U i x) s
  rw [h₂,Finset.sum_congr rfl fun i _ => h₁ i]
  exact eLpNorm_sum_le hV hp

end Curvature.Recovery
