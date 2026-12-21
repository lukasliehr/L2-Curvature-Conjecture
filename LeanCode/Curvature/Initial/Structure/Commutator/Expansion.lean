import Curvature.Initial.Structure.Commutator.Flux

/-!
# The contracted product rule

Lemma 53.5 (`st:x3-067:leaf-commutators`).
Trace the covariant derivative of the restricted one-form.
In the second term both derivatives are tangential.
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

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem expand_Bgrad (s : ℝ) (x : level U u s) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hB : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField D.B) U) :
    letI := (D.embedded s).charted
    ∀ e : Basis (Fin 2) ℝ (TangentSpace J x), Observer.OrthoFrame (D.gamma s x).toBilinForm e →
      D.testDivergence (Tensor.ofFormField D.B) s (dP g u f) x = ∑ i,
        (Tensor.evaluate Fin.elim0 ![D.incl s x (e i), D.incl s x (e i), dP g u f x.val]
          (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
            (Tensor.ofFormField D.B) x.val) +
          ∑ j, D.B x.val (D.incl s x (e i)) (D.incl s x (e j)) *
            Tensor.evaluate Fin.elim0 ![e i,e j] (D.leafHessian s f x)) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite I x.val
  letI := tangent_finite J x
  intro e he
  let T := Tensor.ofFormField D.B
  let Z := dP g u f
  have ha (v w) : twoSlots T x.val v w = D.B x.val v w :=
    Optical.bilinear_ofBilinear (D.B x.val).toBilinForm v w
  have hn (w) : D.B x.val (normal g u x.val) w = 0 := by
    rw [D.B_apply, D.theta_normal_left x.property.1, mul_zero]
  rw [testDivergence, tensor_trace (D.riemannian s), LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : e.repr (((D.riemannian s).flat x).symm
      (Optical.bilinear (D.testDerivative T s Z x) (e i))) i =
      Tensor.evaluate Fin.elim0 ![e i,e i] (D.testDerivative T s Z x) :=
    (he.coord _ i).symm.trans (((D.riemannian s).sharp_apply
      (Optical.bilinear (D.testDerivative T s Z x) (e i)) _).trans (Optical.bilinear_apply _ _ _))
  refine hi.trans ?_
  rw [D.testDerivative_apply T s Z hB (D.smooth_dP hf), ha, hn, mul_zero, sub_zero, ha]
  refine congrArg (_ + ·) ?_
  let X := D.incl s x (e i)
  have ht : mvfderiv I u x.val (D.raisedB x.val X) = 0 := by
    change mvfderiv I u x.val (lapse g u x.val • D.shape x.val X) = 0
    rw [map_smul, D.shape_tangent x.property.1, smul_zero]
  obtain ⟨Y,hY⟩ := (D.tangent_iff s x _).mpr ht
  have hc (j) : e.repr Y j = D.B x.val X (D.incl s x (e j)) := by
    refine (he.coord Y j).symm.trans ?_
    change g x.val (D.incl s x Y) (D.incl s x (e j)) = _
    rw [hY, D.raisedB_lower]
  rw [← D.raisedB_lower, D.metric.symm, ← hY]
  conv_lhs => rw [← e.sum_repr Y]
  simp only [map_sum, map_smul, smul_eq_mul, hc]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (D.leaf_hessian_projected s hf x (e i) (e j))

end Data
end Curvature.Initial.LocalLevels
