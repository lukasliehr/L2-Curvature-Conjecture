import Curvature.Initial.Structure.Reduction.Leaf.Ambient

/-!
# Trace of the ambient derivative with the last slot fixed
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


variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def fixedLast (B : Tensor E 0 3) (z : E) : LinearMap.BilinForm ℝ E where
  toFun v := ((Tensor.covariantEquiv E 3 B).curryLeft v).toLinearMap ![0,z] 0
  map_add' v w := by
    ext y
    simp only [map_add,MultilinearMap.toLinearMap_apply,add_apply,LinearMap.add_apply]
  map_smul' t v := by
    ext y
    simp only [map_smul,MultilinearMap.toLinearMap_apply,smul_apply,
      LinearMap.smul_apply,RingHom.id_apply]

theorem fixedLast_apply (B : Tensor E 0 3) (z v w : E) :
    fixedLast B z v w = Tensor.evaluate Fin.elim0 ![v,w,z] B := by
  rw [← Tensor.covariant_apply]
  change ((Tensor.covariantEquiv E 3 B).curryLeft v).toLinearMap ![0,z] 0 w = _
  rw [MultilinearMap.toLinearMap_apply,MultilinearMap.curryLeft_apply]
  exact congrArg (Tensor.covariantEquiv E 3 B) (by
    funext i; fin_cases i <;> simp [Function.update])

variable (T : Tensor.Field V M 0 2) (Z : TangentField V M)

def testAmbient (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  fixedLast (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric T p) (Z p) +
    (LinearMap.compl₂ (twoSlots T p) (D.metric.vectorDerivative Z p).toLinearMap).flip

theorem testAmbient_apply (p : M) (v w : TangentSpace I p) :
    D.testAmbient T Z p v w =
      Tensor.evaluate Fin.elim0 ![v,w,Z p]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric T p) +
      twoSlots T p w (D.metric.vectorDerivative Z p v) := by
  letI := tangent_finite I p
  rw [testAmbient,LinearMap.add_apply,LinearMap.add_apply,fixedLast_apply]
  rfl

def testTrace (p : M) :=
  LinearMap.trace ℝ _ ((D.metric.flat p).symm.toLinearMap.comp
    (LinearMap.compl₂ (twoSlots T p) (D.metric.vectorDerivative Z p).toLinearMap))

theorem testAmbient_trace (p : M) :
    LinearMap.trace ℝ _ ((D.metric.flat p).symm.toLinearMap.comp (D.testAmbient T Z p)) =
      Tensor.oneFormEquiv _ (D.divergenceTensor T p) (Z p) + D.testTrace T Z p := by
  obtain ⟨e,he⟩ := D.ambient_frame p
  rw [testTrace,D.divergenceTensor_frame T p _ e he,
    LinearMap.trace_eq_matrix_trace ℝ e,LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he.coord,← he.coord]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  change g p ((D.metric.flat p).symm _) _ = _ + g p ((D.metric.flat p).symm _) _
  rw [D.metric.sharp_apply,D.metric.sharp_apply,D.testAmbient_apply]
  rfl

end Curvature.Initial.LocalLevels.Data
