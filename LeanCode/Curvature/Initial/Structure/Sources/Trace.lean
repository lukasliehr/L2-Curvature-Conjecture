import Curvature.Initial.Structure.Sources.Basic

/-!
# Frame-independent metric traces of the normal lapse sources

For an arbitrary ambient test field the derivative in the second
slot is the ambient covariant derivative. This trace is independent
of both the choice and orientation of the orthonormal frame.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


variable (k : BilinearField 𝓘(ℝ,V) M)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem divergenceTensor_frame (A : Tensor.Field V M 0 2) (p : M) (Z : TangentSpace I p)
    (e : Basis ι ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (g p).toBilinForm e) :
    Tensor.oneFormEquiv _ (D.divergenceTensor A p) Z =
      ∑ i, Tensor.evaluate Fin.elim0 ![e i,e i,Z]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric A p) := by
  letI := tangent_finite I p
  let T := Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric A p
  let B : Dual ℝ (TangentSpace I p) :=
    ∑ i, (Tensor.covariantEquiv _ 3 T).toLinearMap ![e i,e i,0] 2
  have hb (w) : B w = ∑ i, Tensor.evaluate Fin.elim0 ![e i,e i,w] T := by
    simp only [B, LinearMap.sum_apply, MultilinearMap.toLinearMap_apply, ← Tensor.covariant_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : Function.update ![e i,e i,(0 : TangentSpace I p)] 2 w = ![e i,e i,w] := by
      funext a
      fin_cases a <;> simp [Function.update]
    rw [hw]
  have H : Tensor.oneFormEquiv _ (tracePair (D.metric.flat p) T) = B := by
    have hg : (Matrix.of fun i j => D.metric.flat p (e i) (e j)) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact he i j
    apply e.ext
    intro l
    have h := tracePair_components (D.metric.flat p) e (D.metric.symm p) T ![l]
    rw [hg, inv_one, Tensor.oneForm_component] at h
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Tensor.components_eq_evaluate, ← Tensor.covariant_apply] at h
    have hw (i : ι) : e ∘ Fin.cons i (Fin.cons i ![l]) = ![e i,e i,e l] := by
      funext a
      fin_cases a <;> rfl
    rw [hb]
    simpa only [hw, ← Tensor.covariant_apply, Matrix.cons_val_zero] using h
  exact (DFunLike.congr_fun H Z).trans (hb Z)

/-- Metric trace of the form taking v,w to T(v,∇_w Z). -/
def derivativeTrace (Z : TangentField V M) (p : M) : ℝ :=
  LinearMap.trace ℝ _ ((D.metric.flat p).symm.toLinearMap.comp
    (LinearMap.compl₂ (D.combined k p) (D.metric.vectorDerivative Z p).toLinearMap))

def sourceC (Z : TangentField V M) (p : M) : ℝ :=
  -(D.mean p) * D.combined k p (normal g u p) (Z p) +
    D.combined k p (D.alpha p) (Z p) + D.derivativeTrace k Z p

theorem derivativeTrace_frame (Z : TangentField V M) (p : M)
    (e : Basis ι ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (g p).toBilinForm e) :
    D.derivativeTrace k Z p = ∑ i, D.combined k p (e i) (D.metric.vectorDerivative Z p (e i)) := by
  rw [derivativeTrace, LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (he.coord _ i).symm.trans ?_
  exact D.metric.sharp_apply
    ((LinearMap.compl₂ (D.combined k p) (D.metric.vectorDerivative Z p).toLinearMap) (e i)) _

theorem sourceC_frame (Z : TangentField V M) (p : M)
    (e : Basis ι ℝ (TangentSpace I p)) (he : Observer.OrthoFrame (g p).toBilinForm e) :
    D.sourceC k Z p = -(D.mean p) * D.combined k p (normal g u p) (Z p) +
      D.combined k p (D.alpha p) (Z p) +
      ∑ i, D.combined k p (e i) (D.metric.vectorDerivative Z p (e i)) := by
  rw [sourceC, D.derivativeTrace_frame k Z p e he]

include D in
theorem ambient_frame (p : M) :
    ∃ e : Basis (Fin 3) ℝ (TangentSpace I p), Observer.OrthoFrame (g p).toBilinForm e := by
  have H := D.metric.exists_ortho p
  rw [D.dim] at H
  exact H

end Data
end Curvature.Initial.LocalLevels
