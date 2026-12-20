import Curvature.Tensor.Commutation.Manifold

/-!
# Commutation of covariant derivatives

Lemma 10.30 (`st:geometry:commutation`). The basis of the tangent space
is arbitrary, as are the two directions of differentiation. The first
inserted vector is the outer derivative. The two inserted slots have
already received their connection corrections.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : M} {g : BilinearField 𝓘(ℝ, E) M}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {r s : ℕ} {U : Set M} {F : Field E M r s} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

/-- **Lemma 10.30**, all upper and lower slots simultaneously. -/
theorem covariant_commutation (hg : SmoothMetric I₀ g)
    (hU : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U)
    (e : Basis κ ℝ (TangentSpace I₀ p)) (X Y : TangentSpace I₀ p)
    (I : Fin r → κ) (J : Fin s → κ) :
    components e r s (insert 0 Y (insert 0 X
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (I, J) -
    components e r s (insert 0 X (insert 0 Y
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (I, J) =
      (∑ i, ∑ k, e.dualBasis (I i) (hg.mixed p X Y (e k)) *
        components e r s (F p) (Function.update I i k, J)) -
      ∑ j, ∑ k, e.dualBasis k (hg.mixed p X Y (e (J j))) *
        components e r s (F p) (I, Function.update J j k) := by
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have h := commutator_inChart hg hχ (mem_chart_source E p) hU hp hF X Y
  have ht := curvatureAction_transfer (preferred b p) e (curvatureEnd hg p X Y) (F p) _ h
  have hs := congrArg (fun A => A I J) ht
  rw [componentArray_sub, Matrix.sub_apply, curvatureAction_apply] at hs
  simpa only [componentArray, Matrix.of_apply, LinearMap.toMatrix_apply, Basis.dualBasis_apply]
    using! hs

/-- All input slots have a minus sign. -/
theorem covariant_commutation_lower (hg : SmoothMetric I₀ g)
    {F : Field E M 0 s} (hU : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U)
    (e : Basis κ ℝ (TangentSpace I₀ p)) (X Y : TangentSpace I₀ p) (J : Fin s → κ) :
    components e 0 s (insert 0 Y (insert 0 X
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (Fin.elim0, J) -
    components e 0 s (insert 0 X (insert 0 Y
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (Fin.elim0, J) =
      -(∑ j, ∑ k, e.dualBasis k (hg.mixed p X Y (e (J j))) *
        components e 0 s (F p) (Fin.elim0, Function.update J j k)) := by
  rw [covariant_commutation hg hU hp hF]
  simp

/-- With no tensor slots, the two covariant derivatives commute. -/
theorem covariant_commutation_scalar (hg : SmoothMetric I₀ g)
    {F : Field E M 0 0} (hU : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U)
    (X Y : TangentSpace I₀ p) :
    insert 0 Y (insert 0 X (covariantDerivative b hg (covariantDerivative b hg F) p)) =
      insert 0 X (insert 0 Y (covariantDerivative b hg (covariantDerivative b hg F) p)) := by
  apply (components (preferred b p) 0 0).injective
  funext ij
  apply sub_eq_zero.mp
  rw [covariant_commutation hg hU hp hF (preferred b p) X Y ij.1 ij.2]
  simp

/-- With one output slot, the action is the matrix of the vector curvature. -/
theorem covariant_commutation_vector (hg : SmoothMetric I₀ g)
    {F : Field E M 1 0} (hU : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U)
    (e : Basis κ ℝ (TangentSpace I₀ p)) (X Y : TangentSpace I₀ p) (i : κ) :
    components e 1 0 (insert 0 Y (insert 0 X
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (![i], Fin.elim0) -
    components e 1 0 (insert 0 X (insert 0 Y
      (covariantDerivative b hg (covariantDerivative b hg F) p))) (![i], Fin.elim0) =
      ∑ k, e.dualBasis i (hg.mixed p X Y (e k)) * components e 1 0 (F p) (![k], Fin.elim0) := by
  rw [covariant_commutation hg hU hp hF]
  have he (k : κ) : Function.update ![i] 0 k = ![k] := by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
    rfl
  simp [he]

end Curvature.Tensor
