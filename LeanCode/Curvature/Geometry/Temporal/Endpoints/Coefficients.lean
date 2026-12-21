import Curvature.Geometry.Temporal.Endpoints.Continuation
import Curvature.Geometry.RicciCoordinates.Basic

/-!
# Continuity of the spatial terms of normal evolution

Lemma 10.49. The metric and second form have one time derivative,
whereas for the lapse we use only continuity of spatial words.

See `st:fd010-1:normal-velocity`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)
open Parameter (OnBoxes Regular)

namespace Parametrization
open RicciCoordinates (Mat)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {z : Model}
    (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)

include h hχ hz

omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem G_continuous : ContinuousWithinAt (P.G χ) (J.carrier ×ˢ χ.target) z := by
  have hc : ContinuousOn (P.G χ) (J.carrier ×ˢ χ.target) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_matrix fun i j => ?_
    exact continuousOn_iff_continuous_restrict.mp
      ((P.metric_regular h hχ i j _ _ J.connected J.interior_nonempty
        χ.open_target Subset.rfl).base.continuous)
  exact hc z hz

theorem K_continuous : ContinuousWithinAt (P.K h χ) (J.carrier ×ˢ χ.target) z := by
  have hc : ContinuousOn (P.K h χ) (J.carrier ×ˢ χ.target) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_matrix fun i j => ?_
    exact continuousOn_iff_continuous_restrict.mp
      ((P.second_regular h hχ i j _ _ J.connected J.interior_nonempty
        χ.open_target Subset.rfl).base.continuous)
  exact hc z hz

theorem inverse_continuous :
    ContinuousWithinAt (fun y => (P.G χ y)⁻¹) (J.carrier ×ˢ χ.target) z := by
  have hu := (P.G_posDef h hχ hz).isUnit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  have hi : ContinuousAt Ring.inverse (P.G χ z) :=
    (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).continuousAt
  exact hi.comp_continuousWithinAt (P.G_continuous h hχ hz)

theorem inv_entry (i j : Fin 3) :
    ContinuousWithinAt (fun y => (P.G χ y)⁻¹ i j) (J.carrier ×ˢ χ.target) z :=
  (RicciCoordinates.coord i j).continuous.continuousAt.comp_continuousWithinAt (P.inverse_continuous h hχ hz)

theorem K_entry (i j : Fin 3) :
    ContinuousWithinAt (fun y => P.K h χ y i j) (J.carrier ×ˢ χ.target) z :=
  (RicciCoordinates.coord i j).continuous.continuousAt.comp_continuousWithinAt (P.K_continuous h hχ hz)

theorem square_entry (i j : Fin 3) :
    ContinuousWithinAt (fun y => (P.K h χ y * (P.G χ y)⁻¹ * P.K h χ y) i j)
      (J.carrier ×ˢ χ.target) z := by
  have hk := P.K_continuous h hχ hz
  exact (RicciCoordinates.coord i j).continuous.continuousAt.comp_continuousWithinAt
    ((hk.mul (P.inverse_continuous h hχ hz)).mul hk)

theorem n_continuous :
    ContinuousWithinAt (P.n χ) (J.carrier ×ˢ χ.target) z :=
  P.lapse_spatial_continuous h hχ [] z hz

theorem n_part (i : Fin 3) :
    ContinuousWithinAt (part (space i) (P.n χ)) (J.carrier ×ˢ χ.target) z := by
  rw [space,Parameter.part_space]
  exact P.lapse_spatial_continuous h hχ [i] z hz

omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem G_part (k i j : Fin 3) :
    ContinuousWithinAt (part (space k) (fun y => P.G χ y i j)) (J.carrier ×ˢ χ.target) z := by
  rw [space,Parameter.part_space]
  exact ((P.metric_regular h hχ i j _ _ J.connected J.interior_nonempty χ.open_target
    Subset.rfl).level [k]).continuous z hz

theorem connection_continuous (k i j : Fin 3) :
    ContinuousWithinAt (fun y => connection (P.G χ) y k i j) (J.carrier ×ˢ χ.target) z := by
  unfold connection RicciCoordinates.G RicciCoordinates.L
  refine continuousWithinAt_const.mul (Endpoints.sum fun l => ?_)
  exact (P.inv_entry h hχ hz k l).mul (((P.G_part h hχ hz i j l).add
    (P.G_part h hχ hz j i l)).sub (P.G_part h hχ hz l i j))

theorem hessian_continuous (i j : Fin 3) :
    ContinuousWithinAt (fun y => hessian (P.G χ) (P.n χ) y i j)
      (J.carrier ×ˢ χ.target) z := by
  simp only [hessian,Matrix.of_apply]
  refine ContinuousWithinAt.sub ?_ (Endpoints.sum fun k =>
    (P.connection_continuous h hχ hz k i j).mul (P.n_part h hχ hz k))
  simp only [space,Parameter.part_space]
  exact P.lapse_spatial_continuous h hχ [i,j] z hz

end Parametrization
end Curvature.Temporal
