import Curvature.Initial.Structure.NormalSlots.Basic

/-!
# Covariant product rule on the second form

For `st:initial-angular:structure` (c), the coefficient functions
along the two test fields may be computed on any smaller open set.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U W : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {X Y : TangentField V M}

local notation "I" => 𝓘(ℝ,V)

theorem theta_value (q : M) (z : Fin 2 → TangentSpace I q) :
    Optical.value (Tensor.ofFormField D.theta q) z = D.theta q (z 0) (z 1) := by
  letI := tangent_finite I q
  rw [Tensor.ofFormField,Optical.value_bilinear]
  rfl

theorem theta_action (Z : TangentField V M) (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) :
    Tensor.evaluate Fin.elim0 ![Z p,X p,Y p]
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
        (Tensor.ofFormField D.theta) p) =
      act Z (fun q => D.theta q (X q) (Y q)) p -
        D.theta p (D.metric.toSmoothMetric.cov Z X p) (Y p) -
        D.theta p (X p) (D.metric.toSmoothMetric.cov Z Y p) := by
  let B : Fin 2 → TangentField V M := ![X,Y]
  have hb : ∀ i, SmoothOn (B i) W := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have he : ![X p,Y p] = fun i => B i p := by
    funext i
    fin_cases i <;> rfl
  rw [D.theta_cov,he,Optical.covAlong_value D.metric.toSmoothMetric ho hp
    (Optical.regular_mono (D.smooth_theta (finBasis ℝ V)) hw) Z hb,
    Fin.sum_univ_two,← sub_sub]
  simp only [D.theta_value,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

theorem normalTheta_action (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : SmoothOn X W) (hY : SmoothOn Y W) :
    D.normalTheta p (X p) (Y p) =
      act (normal g u) (fun q => D.theta q (X q) (Y q)) p -
        D.theta p (D.metric.toSmoothMetric.cov (normal g u) X p) (Y p) -
        D.theta p (X p) (D.metric.toSmoothMetric.cov (normal g u) Y p) := by
  rw [D.normalTheta_apply,D.theta_action (normal g u) ho hw hp hX hY]

end Curvature.Initial.LocalLevels.Data
