import Curvature.Initial.Structure.Sources.Trace

/-!
# Product rule with unrestricted ambient test vectors
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Atlas
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


variable (T : Tensor.Field V M 0 2)

/-- Evaluate a covariant two-tensor on separate tangent slots. -/
def twoSlots (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  Optical.bilinear (T p)

theorem twoSlots_value (p : M) (X : Fin 2 → TangentSpace I p) :
    Optical.value (T p) X = twoSlots T p (X 0) (X 1) :=
  letI := tangent_finite I p
  Optical.value_two _ _

variable {T} {W : Set M} {p : M} {Y Z : TangentField V M}

theorem smooth_test_pair (ho : IsOpen W)
    (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T W) (hY : SmoothOn Y W) (hZ : SmoothOn Z W) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun q => twoSlots T q (Y q) (Z q)) W := by
  let B : Fin 2 → TangentField V M := ![Y,Z]
  have hb (i) : SmoothOn (B i) W := by fin_cases i; exact hY; exact hZ
  refine (Optical.smooth_value ho hT hb).congr fun q _ => ?_
  rw [twoSlots_value]
  rfl

theorem derivative_twoSlots (ho : IsOpen W) (hp : p ∈ W)
    (hT : Tensor.RegularOn (finBasis ℝ V) ∞ T W) (hY : SmoothOn Y W) (hZ : SmoothOn Z W)
    (v : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,Y p,Z p]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric T p) =
      mvfderiv I (fun q => twoSlots T q (Y q) (Z q)) p v -
        twoSlots T p (D.metric.vectorDerivative Y p v) (Z p) -
        twoSlots T p (Y p) (D.metric.vectorDerivative Z p v) := by
  letI := tangent_finite I p
  obtain ⟨X,_,rfl⟩ := prescribed p v
  let B : Fin 2 → TangentField V M := ![Y,Z]
  have hb (i) : SmoothOn (B i) W := by fin_cases i; exact hY; exact hZ
  have he : ![Y p,Z p] = fun i => B i p := by
    funext i
    fin_cases i <;> rfl
  have h0 :
      Tensor.evaluate Fin.elim0 ![X p,Y p,Z p]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric T p) =
      Optical.value (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric X T p)
        ![Y p,Z p] := by
    rw [Tensor.covAlong,← Tensor.covariantDerivative_insert,Optical.value_insert]
    rfl
  rw [h0,he,Optical.covAlong_value D.metric.toSmoothMetric ho hp hT X hb,
    Fin.sum_univ_two,← sub_sub]
  simp only [twoSlots_value,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

end Curvature.Initial.LocalLevels.Data
