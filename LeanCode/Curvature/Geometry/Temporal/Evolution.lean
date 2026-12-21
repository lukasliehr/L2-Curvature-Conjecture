import Curvature.Geometry.Temporal.Gauss
import Curvature.Geometry.Temporal.Endpoints.Mean
import Curvature.Geometry.Temporal.Endpoints.Intrinsic
import Curvature.Geometry.Temporal.NormalExtension

/-!
# Evolution, volume and the maximal lapse equation for C¹ normal data

Lemmas 10.49 and 10.51 and Proposition 10.52. All times are in the
original domain and every time derivative is taken within that domain.
The second and fourth equations use the full ambient curvature.
Vacuum and maximality are imposed only in the consequences that use them.

See `st:fd010-1:normal-velocity`, `st:fd010-1:normal-consequences`, `st:geometry:normal-parametrization-identities`.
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
open Sobolev (axis)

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

include hχ hz in
theorem evolution_in_chart (i j : Fin 3) :
    (P.K h χ z).IsSymm ∧
    HasDerivWithinAt (fun r => P.G χ (r,z.2) i j)
      (-2 * P.n χ z * P.K h χ z i j) J.carrier z.1 ∧
    HasDerivWithinAt (fun r => P.K h χ (r,z.2) i j)
      (-hessian (P.G χ) (P.n χ) z i j + P.n χ z * P.electricMatrix h χ z i j -
        P.n χ z * (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j) J.carrier z.1 ∧
    HasDerivWithinAt (fun r => contract (P.G χ (r,z.2)) (P.K h χ (r,z.2)))
      (-laplacian (P.G χ) (P.n χ) z + P.n χ z * normSq (P.G χ z) (P.K h χ z) +
        P.n χ z * P.normalRicci h χ z) J.carrier z.1 ∧
    HasDerivWithinAt (fun r => Real.sqrt (P.G χ (r,z.2)).det)
      (-P.n χ z * P.mean h ⟨z.1,hz.1⟩ (χ.symm z.2) * Real.sqrt (P.G χ z).det)
      J.carrier z.1 :=
  ⟨P.gauss_K_symm h hχ hz, P.metric_time h hχ hz i j, P.second_time h hχ hz i j,
    (P.trace_evolution h hχ hz).2, P.density_deriv h hχ
      (fun a ha y hy => P.metric_time h hχ (z := (a,y)) ⟨ha,hy⟩) ⟨z.1,hz.1⟩ hz.2⟩

include hχ hz in
theorem adm (hv : h.slab.metric.toSmoothMetric.Vacuum) (i j : Fin 3) :
    HasDerivWithinAt (fun r => P.K h χ (r,z.2) i j)
      (-hessian (P.G χ) (P.n χ) z i j + P.n χ z *
        (Chart.ricci (Atlas.coefficients χ (P.metric z.1)) z.2 (axis i) (axis j) +
          P.mean h ⟨z.1,hz.1⟩ (χ.symm z.2) * P.K h χ z i j -
          2 * (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j)) J.carrier z.1 := by
  have H := P.second_time h hχ hz i j
  rw [P.contracted_gauss_matrix h hv hχ hz] at H
  convert H using 1
  ring

theorem maximal_lapse (hv : h.slab.metric.toSmoothMetric.Vacuum)
    (hm : ∀ s : J, ∀ x, P.mean h s x = 0) (s : J) (x : N) :
    Harmonic.laplacian (P.riemannian h s) (lapse I g t ∘ ambient F s) x =
      lapse I g t (F (s.val,x)) * Initial.normSq (P.riemannian h s) (P.second h s.val) x := by
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  let y := χ x
  have hy : y ∈ χ.target := χ.map_source hx
  have h0 (r : ℝ) (hr : r ∈ J.carrier) :
      contract (P.G χ (r,y)) (P.K h χ (r,y)) = 0 :=
    (P.mean_spatial h hχ (z := (r,y)) ⟨hr,hy⟩).trans (hm ⟨r,hr⟩ _)
  have he : HasDerivWithinAt (fun r => contract (P.G χ (r,y)) (P.K h χ (r,y))) 0
      J.carrier s.val :=
    (hasDerivWithinAt_const s.val J.carrier (0:ℝ)).congr h0 (h0 _ s.property)
  have hd := P.mean_time h hχ (z := (s.val,y)) ⟨s.property,hy⟩
  have hR : P.normalRicci h χ (s.val,y) = 0 := by
    rw [normalRicci,SmoothMetric.ricciValue,hv]
    rfl
  have H := (hd.derivWithin (J.uniqueDiff _ s.property)).symm.trans (he.derivWithin (J.uniqueDiff _ s.property))
  rw [hR,mul_zero,add_zero] at H
  have hx' : χ.symm y = x := χ.left_inv hx
  simp only [n,inLabels,hx'] at H
  exact (neg_add_eq_zero.mp H)

theorem maximal_volume [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (hm : ∀ s : J, ∀ x, P.mean h s x = 0) (s r : J) :
    Harmonic.volumeMeasure (P.riemannian h s) = Harmonic.volumeMeasure (P.riemannian h r) :=
  P.volume_eq h (EuclideanSpace.basisFun (Fin 3) ℝ)
    (fun _ hc a ha y hy => P.metric_time h hc (z := (a,y)) ⟨ha,hy⟩) hm s r

end Parametrization
end Curvature.Temporal
