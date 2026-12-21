import Curvature.Initial.Structure.Sources.Basic
import Curvature.Tensor.Commutation

/-!
# The two curvature corrections on the input tensor

Lemma 49.14 (`st:initial-angular:reductions`). The Hessian is the
second covariant derivative as a tensor, with the differentiating
directions in its first two slots. Each of the remaining covariant
slots contributes a negative curvature action.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Reduction
open Tensor

variable {W ι : Type*} [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι]

private theorem left_slot (b : Basis ι ℝ W) (A : LinearMap.BilinForm ℝ W) (v w : W) :
    (∑ i, b.dualBasis i v * A (b i) w) = A v w := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Basis.dualBasis_apply]

private theorem right_slot (b : Basis ι ℝ W) (A : LinearMap.BilinForm ℝ W) (v w : W) :
    (∑ i, b.dualBasis i w * A v (b i)) = A v w := by
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {p : M}

local notation "I" => 𝓘(ℝ,V)
variable (hg : SmoothMetric 𝓘(ℝ,V) g)


theorem slots (ho : IsOpen U) (hp : p ∈ U)
    (hk : RegularOn (finBasis ℝ V) ∞ (ofFormField k) U) (X Y v w : TangentSpace I p) :
    Optical.value (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p) ![X,Y,v,w] - Optical.value (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p) ![Y,X,v,w] =
      -(k p (hg.mixed p X Y v) w + k p v (hg.mixed p X Y w)) := by
  letI := tangent_finite I p
  let e := preferred (finBasis ℝ V) p
  let A := (k p).toBilinForm
  let R := curvatureEnd hg p X Y
  let B := A.comp R LinearMap.id + A.comp LinearMap.id R
  have he : Tensor.insert 0 Y (Tensor.insert 0 X (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p)) -
      Tensor.insert 0 X (Tensor.insert 0 Y (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p)) = -(ofBilinear B) := by
    apply (components e 0 2).injective
    funext ⟨i,j⟩
    rw [Subsingleton.elim i Fin.elim0,map_sub,Pi.sub_apply,
      covariant_commutation_lower hg ho hp hk,map_neg,Pi.neg_apply]
    simp only [Fin.sum_univ_two,components_eq_evaluate,ofFormField,ofBilinear_apply,
      Function.comp_apply,Function.update_self,Function.update_of_ne (show (0:Fin 2) ≠ 1 by decide),
      Function.update_of_ne (show (1:Fin 2) ≠ 0 by decide)]
    rw [left_slot,right_slot]
    rfl
  have hh := congrArg (evaluate Fin.elim0 ![v,w]) he
  rw [map_sub,map_neg,ofBilinear_apply] at hh
  change Optical.value (Tensor.insert 0 Y (Tensor.insert 0 X (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p))) ![v,w] -
      Optical.value (Tensor.insert 0 X (Tensor.insert 0 Y (covariantDerivative (finBasis ℝ V) hg (covariantDerivative (finBasis ℝ V) hg (ofFormField k)) p))) ![v,w] = _ at hh
  rw [Optical.value_insert,Optical.value_insert,Optical.value_insert,Optical.value_insert] at hh
  exact hh

end Curvature.Initial.LocalLevels.Reduction
