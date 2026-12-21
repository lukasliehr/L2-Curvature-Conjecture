import Curvature.Initial.LevelData.TraceSplit
import Curvature.Initial.Structure.Hessian.Evaluation
import Curvature.Tensor.Derivative.Metric
import Curvature.Tensor.Vector.Derivative

/-!
# The divergence of a metric dual

For the second identity of `st:initial-angular:reductions`, the
trace of the derivative of a one-form agrees with the divergence of
its metric dual. The new derivative slot stays in first position.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Reduction
open Tensor Tensor.WeightedContractions

theorem raise_oneForm {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (L : W ≃ₗ[ℝ] Dual ℝ W) (F : Tensor W 0 1) :
    vectorEquiv W ((lower L 0 0).symm F) = L.symm (oneFormEquiv W F) := by
  induction F using Tensor.induction (finBasis ℝ W) with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul t a ha => simp only [map_smul,ha]
  | elem u v =>
    rw [raise_elementary,vectorEquiv_elementary,oneFormEquiv_elementary,Fin.insertNth_apply_same]

variable {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold 𝓘(ℝ,V) ∞ M] {g : BilinearField 𝓘(ℝ,V) M}
    {U : Set M} {p : M} (h : IsRiemannian 𝓘(ℝ,V) g)
    {F : Field V M 0 1}

local notation "I" => 𝓘(ℝ,V)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Raising the slot commutes with the derivative on the open set. -/
theorem derivative_dual (ho : IsOpen U) (hp : p ∈ U)
    (hF : RegularOn (finBasis ℝ V) ∞ F U) (v : TangentSpace I p) :
    (h.flat p).symm (oneFormEquiv _ (covAt (finBasis ℝ V) h.toSmoothMetric F p v)) =
      h.vectorDerivative (fun q => (h.flat q).symm (oneFormEquiv _ (F q))) p v := by
  let hg := h.toSmoothMetric
  let b := finBasis ℝ V
  let R := (hg.lowerSlot (0 : Fin 1) (0 : Fin 1)).symm F
  have he : vectorFieldEquiv V M R =
      fun q => (h.flat q).symm (oneFormEquiv _ (F q)) := by
    funext q
    letI := tangent_finite I q
    exact raise_oneForm (h.flat q) (F q)
  have hr : RegularOn b ∞ R U := hg.smooth_raiseSlot b 0 0 hF
  letI := tangent_finite I p
  obtain ⟨X,_,rfl⟩ := Data.prescribed p v
  have hh := vectorFieldEquiv_covAt b hg ho hp hr (X p)
  rw [he] at hh
  refine Eq.trans ?_ hh
  change _ = vectorEquiv _ (covAlong b hg X ((hg.lowerSlot 0 0).symm F) p)
  rw [covAlong_raiseSlot hg X ho hp hF,raise_oneForm]
  rfl

theorem trace_dual (ho : IsOpen U) (hp : p ∈ U)
    (hF : RegularOn (finBasis ℝ V) ∞ F U) :
    letI := tangent_finite I p
    scalarEquiv _ (tracePair (h.flat p)
      (covariantDerivative (finBasis ℝ V) h.toSmoothMetric F p)) =
    Coarea.divergence h.toSmoothMetric (fun q => (h.flat q).symm (oneFormEquiv _ (F q))) p := by
  letI := tangent_finite I p
  rw [tensor_trace h,Coarea.divergence]
  apply congrArg (LinearMap.trace ℝ _)
  apply LinearMap.ext
  intro v
  refine Eq.trans ?_ (derivative_dual h ho hp hF v)
  apply congrArg (h.flat p).symm
  ext w
  rw [Optical.bilinear_apply,Optical.value,Data.evaluate_two,
    covariantDerivative_insert,insert_oneForm]

end Curvature.Initial.LocalLevels.Reduction
