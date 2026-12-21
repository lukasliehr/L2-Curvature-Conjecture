import Curvature.Geometry.Temporal.Interior
import Curvature.Geometry.Temporal.Endpoints.Ambient

/-!
# Normal evolution in a spatial chart up to both time faces

Lemma 10.49. The extended chart is held fixed while approaching an
included endpoint from the time interior. Only the validity of the
equations at interior times and the continuity proved for each term
on the given domain are needed.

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
open Chart (christoffel)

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

variable {a : M} {B : E → Chart.Form E} {U : Set E}
    (A : MetricRepresentative I g a (inLabels F χ z) B U)

include h hχ hz

theorem metric_time (i j : Fin 3) :
    HasDerivWithinAt (fun r => P.G χ (r,z.2) i j) (-2 * P.n χ z * P.K h χ z i j) J.carrier z.1 := by
  refine Endpoints.continue_deriv (v := fun y => -2 * P.n χ y * P.K h χ y i j)
    self_mem_nhdsWithin hz χ.open_target (P.metric_regular h hχ i j)
    ((continuousWithinAt_const.mul (P.n_continuous h hχ hz)).mul (P.K_entry h hχ hz i j)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨_,hy'⟩ := h.slab.metric.representative_spec (inLabels F χ y)
  exact (P.interior_evolution h hχ hy hy').2.2.2.1 i j

theorem second_time (i j : Fin 3) :
    HasDerivWithinAt (fun r => P.K h χ (r,z.2) i j)
      (-hessian (P.G χ) (P.n χ) z i j + P.n χ z * P.electricMatrix h χ z i j -
        P.n χ z * (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j) J.carrier z.1 := by
  obtain ⟨_,A⟩ := h.slab.metric.representative_spec (inLabels F χ z)
  have hn := P.n_continuous h hχ hz
  refine Endpoints.continue_deriv (v := fun y =>
    -hessian (P.G χ) (P.n χ) y i j + P.n χ y * P.electricMatrix h χ y i j -
      P.n χ y * (P.K h χ y * (P.G χ y)⁻¹ * P.K h χ y) i j)
    self_mem_nhdsWithin hz χ.open_target (P.second_regular h hχ i j)
    (((P.hessian_continuous h hχ hz i j).neg.add (hn.mul (P.electric_continuous h hχ hz A i j))).sub
      (hn.mul (P.square_entry h hχ hz i j))) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨_,hy'⟩ := h.slab.metric.representative_spec (inLabels F χ y)
  exact (P.interior_evolution h hχ hy hy').2.2.2.2.2.1 i j

include A

theorem frame_time (i : Fin 3) :
    let y := extChartAt I a (inLabels F χ z)
    HasDerivWithinAt (fun r => P.e χ a i (r,z.2))
      (part (space i) (P.n χ) z • P.T χ a z +
        P.n χ z • (part (space i) (P.T χ a) z + christoffel B y (P.e χ a i z) (P.T χ a z)) -
        christoffel B y (P.n χ z • P.T χ a z) (P.e χ a i z)) J.carrier z.1 := by
  intro y
  have hn := P.n_continuous h hχ hz
  have he := P.e_continuous hχ hz A.source i
  have ht := P.T_continuous h hχ hz A.source
  have hg := P.gamma_continuous hz A
  refine Endpoints.continue_deriv (v := fun w =>
    let q := extChartAt I a (inLabels F χ w)
    part (space i) (P.n χ) w • P.T χ a w +
        P.n χ w • (part (space i) (P.T χ a) w + christoffel B q (P.e χ a i w) (P.T χ a w)) -
        christoffel B q (P.n χ w • P.T χ a w) (P.e χ a i w))
    (P.region_mem ⟨hz,A.source⟩) hz χ.open_target (P.e_regular hχ a i)
    ((((P.n_part h hχ hz i).smul ht).add (hn.smul ((P.T_part h hχ hz A.source i).add
      ((hg.clm_apply he).clm_apply ht)))).sub ((hg.clm_apply (hn.smul ht)).clm_apply he)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _
    (Set.prod_mono interior_subset Subset.rfl) (P.rep_eventually hz A)] with w hw hw'
  exact (P.interior_evolution h hχ hw hw').2.1 i

theorem normal_time :
    let y := extChartAt I a (inLabels F χ z)
    HasDerivWithinAt (fun r => P.T χ a (r,z.2))
      ((∑ i, ∑ j, ((P.G χ z)⁻¹ i j * part (space i) (P.n χ) z) • P.e χ a j z) -
        christoffel B y (P.n χ z • P.T χ a z) (P.T χ a z)) J.carrier z.1 := by
  intro y
  have hn := P.n_continuous h hχ hz
  have ht := P.T_continuous h hχ hz A.source
  have hg := P.gamma_continuous hz A
  refine Endpoints.continue_deriv (v := fun w =>
    (∑ i, ∑ j, ((P.G χ w)⁻¹ i j * part (space i) (P.n χ) w) • P.e χ a j w) -
      christoffel B (extChartAt I a (inLabels F χ w)) (P.n χ w • P.T χ a w) (P.T χ a w))
    (P.region_mem ⟨hz,A.source⟩) hz χ.open_target (P.normal_regular h hχ a)
    (ContinuousWithinAt.sub (Endpoints.sum fun i => Endpoints.sum fun j =>
      ((P.inv_entry h hχ hz i j).mul (P.n_part h hχ hz i)).smul (P.e_continuous hχ hz A.source j))
      ((hg.clm_apply (hn.smul ht)).clm_apply ht)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _
    (Set.prod_mono interior_subset Subset.rfl) (P.rep_eventually hz A)] with w hw hw'
  exact (P.interior_evolution h hχ hw hw').2.2.1

end Parametrization
end Curvature.Temporal
