import Curvature.Tensor.Commutation.Chart

/-!
# Curvature of the tensor connection on the manifold

Use constant-coordinate vector fields in a compatible chart containing
the point. Their commutator vanishes. The two corrections on the first
derivative slot are equal by torsion-freeness. The remaining matrix is
the actual curvature endomorphism in that chart.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F : Field E M r s} {b : Basis ι ℝ E}

local notation "I₀" => 𝓘(ℝ, E)

/-- The vector curvature operator in its last slot. -/
def curvatureEnd (hg : SmoothMetric I₀ g) (p : M) (X Y : TangentSpace I₀ p) :
    Module.End ℝ (TangentSpace I₀ p) where
  toFun := hg.mixed p X Y
  map_add' u v := by simp only [SmoothMetric.mixed, map_add]
  map_smul' t v := by simp only [SmoothMetric.mixed, map_smul, RingHom.id_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem componentArray_inChart (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (F : Field E M r s) :
    componentArray (coordinateBasis hχ hp b) (F p) = chartArray b χ F (χ p) :=
  Matrix.ext fun I J => (inChart_apply b hχ hp F I J).symm

omit [FiniteDimensional ℝ E] in
theorem frameMatrix_add (b : Basis ι ℝ E) (L A : Lin E E) :
    frameMatrix b (L + A) = frameMatrix b L + frameMatrix b A :=
  map_add (LinearMap.toMatrix b b) L.toLinearMap A.toLinearMap

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem curvature_matrix (b : Basis ι ℝ E) (g : BilinearField I₀ M)
    (χ : OpenPartialHomeomorph M E) (x u v : E) :
    frameMatrix b (curvatureOp (christoffel (coefficients χ g)) x u v) =
      gammaDerivative b g χ x u v - gammaDerivative b g χ x v u +
        (gamma b g χ x u * gamma b g χ x v - gamma b g χ x v * gamma b g χ x u) := by
  let G := christoffel (coefficients χ g)
  have he : curvatureOp G x u v =
      (fderiv ℝ G x u v - fderiv ℝ G x v u) +
        ((G x u).comp (G x v) - (G x v).comp (G x u)) := by
    ext w
    simp only [curvatureOp_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [he, frameMatrix_add, frameMatrix_sub, frameMatrix_sub, frameMatrix_comp, frameMatrix_comp]
  rfl

theorem curvatureEnd_matrix (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) (X Y : TangentSpace I₀ p) :
    let B := coordinateBasis hχ hp b
    let u := differential hχ hp X
    let v := differential hχ hp Y
    LinearMap.toMatrix B B (curvatureEnd hg p X Y) =
      frameMatrix b (curvatureOp (christoffel (coefficients χ g)) (χ p) u v) := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply, coordinateBasis_apply, coordinateBasis, Basis.map_repr,
    frameMatrix_apply, Basis.dualBasis_apply]
  change b.repr (differential hχ hp
    (hg.mixed p X Y ((differential hχ hp).symm (b j)))) i = _
  rw [hg.mixed_inChart hχ hp, ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem constant_at (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (X : TangentSpace I₀ p) : constantField χ (differential hχ hp X) p = X := by
  apply (differential hχ hp).injective
  rw [← vectorCoords_apply hχ hp, constantField_coords hχ _ (χ.map_source hp)]

/-- Use a coordinate frame for the tensor components but allow both
differentiating directions to be arbitrary tangent vectors. -/
theorem commutator_inChart (hg : SmoothMetric I₀ g)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (X Y : TangentSpace I₀ p) :
    let B := coordinateBasis hχ hp b
    let D := covariantDerivative b hg (covariantDerivative b hg F) p
    componentArray B (insert 0 Y (insert 0 X D) - insert 0 X (insert 0 Y D)) =
      curvatureAction (LinearMap.toMatrix B B (curvatureEnd hg p X Y)) (componentArray B (F p)) := by
  let u := differential hχ hp X
  let v := differential hχ hp Y
  let x := constantField χ u
  let y := constantField χ v
  let W := U ∩ χ.source
  have ho : IsOpen W := hU.inter χ.open_source
  have hw : p ∈ W := ⟨hu, hp⟩
  have hx : SmoothOn x W := (constantField_smooth hχ u).mono inter_subset_right
  have hy : SmoothOn y W := (constantField_smooth hχ v).mono inter_subset_right
  have hf : RegularOn b ∞ F W := fun ξ hξ I J =>
    (hF ξ hξ I J).mono (inter_subset_inter_right _ (preimage_mono inter_subset_left))
  have he : hg.cov x y p = hg.cov y x p := by
    apply (differential hχ hp).injective
    rw [hg.cov_constant hχ hp u v, hg.cov_constant hχ hp v u,
      (hg.chart_metric hχ).christoffel_symm (χ.map_source hp)]
  have he' : covAlong b hg (hg.cov x y) F p = covAlong b hg (hg.cov y x) F p :=
    covAlong_congr b hg ho hw (fun _ _ => rfl) he
  have hxy := covariantDerivative_twice hg ho hw hf x hy
  have hyx := covariantDerivative_twice hg ho hw hf y hx
  have hx' : x p = X := constant_at hχ hp X
  have hy' : y p = Y := constant_at hχ hp Y
  rw [hx', hy', he'] at hxy
  rw [hx', hy'] at hyx
  dsimp only
  rw [hxy, hyx, sub_sub_sub_cancel_right, componentArray_sub, componentArray_inChart b hχ hp,
    componentArray_inChart b hχ hp, componentArray_inChart b hχ hp F,
    curvatureEnd_matrix b hg hχ hp, curvature_matrix]
  exact covAlong_commutator hg hχ hp ho hw hf u v hx hy

end Curvature.Tensor
