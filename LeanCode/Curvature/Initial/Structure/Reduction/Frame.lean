import Curvature.Initial.Structure.Reduction.Array
import Curvature.Initial.Structure.Sources.Basic
import Curvature.Initial.RicciNorm

/-!
# The algebraic residual in a Riemannian orthonormal frame

Lemma 49.14 (`st:initial-angular:reductions`). Estimate the
component expression for the three terms of the expansion.
Identification with the differentiated constraint one-form is
a separate differential identity.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open DivCurl (arrayNorm blockNorm threeNorm)
variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
variable (k : BilinearField 𝓘(ℝ,V) M) {p : M}
    (e : Basis Spatial ℝ (TangentSpace 𝓘(ℝ,V) p))
    (he : Observer.OrthoFrame (g p).toBilinForm e)

def values₂ (T : BilinearField 𝓘(ℝ,V) M) (e : Basis Spatial ℝ (TangentSpace 𝓘(ℝ,V) p)) :
    Block := Matrix.of fun i j => T p (e i) (e j)

def derivative₃ : ThreeArray Spatial :=
  fun i j l => Tensor.evaluate Fin.elim0 ![e i,e j,e l]
    (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric (Tensor.ofFormField k) p)

def componentsP : Spatial → ℝ :=
  Curvature.Initial.Reduction.residual (values₂ k e) (values₂ D.theta e)
    (e.repr (D.alpha p)) (e.repr (normal g u p)) (D.derivative₃ k e)
    (RicciNorm.array D.metric p e)

include he in
theorem form_norm :
    D.metric.tensorNorm (Tensor.ofFormField k p) = blockNorm (values₂ k e) := by
  letI := tangent_finite 𝓘(ℝ,V) p
  have hh : ∀ i j, D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_block hh]
  congr 1
  ext i j
  rw [Tensor.ofFormField,DivCurl.tensorBlock_ofBilinear]
  rfl

include he in
theorem derivative_norm :
    D.metric.tensorNorm
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric (Tensor.ofFormField k) p) =
      threeNorm (D.derivative₃ k e) := by
  have hh : ∀ i j, D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_three hh]
  apply congrArg threeNorm
  funext i j l
  rw [DivCurl.tensorThree,Tensor.components_eq_evaluate]
  have hw : e ∘ ![i,j,l] = ![e i,e j,e l] := by funext a; fin_cases a <;> rfl
  rw [hw,Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
  rfl

include he in
theorem componentsP_bound (hp : p ∈ U) :
    arrayNorm (D.componentsP k e) ≤ 324 *
      ((D.metric.tensorNorm (Tensor.ofFormField D.theta p) + √(g p (D.alpha p) (D.alpha p)) +
        D.metric.tensorNorm (Tensor.ofFormField k p)) *
          D.metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
            (Tensor.ofFormField k) p) +
        D.metric.tensorNorm (Tensor.ofFormField k p) *
          D.metric.tensorNorm (D.metric.ricciJetTensor 0 p)) := by
  have ha (v : TangentSpace 𝓘(ℝ,V) p) : arrayNorm (fun i => e.repr v i) = √(g p v v) :=
    congrArg Real.sqrt (he.squared v).symm
  have hn : arrayNorm (fun i => e.repr (normal g u p) i) = 1 := by
    rw [ha,D.unit hp,Real.sqrt_one]
  rw [D.form_norm D.theta e he,D.form_norm k e he,D.derivative_norm k e he,
    RicciNorm.ricci D.metric he,← ha]
  exact Curvature.Initial.Reduction.estimate _ _ _ _ _ hn (RicciNorm.skew _)

end Curvature.Initial.LocalLevels.Data
