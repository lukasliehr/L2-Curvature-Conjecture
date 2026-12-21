import Curvature.Geometry.Temporal.Spatial.Hessian
import Curvature.Geometry.Temporal.Gauss.Matrix

/-!
# Scalar contractions on the label manifold

For `st:fd010-1:normal-consequences`, identify the spatial Laplacian
of the lapse, the mean, and the full squared norm of the second form
from the evolution equations with the geometric quantities on each leaf.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Sobolev (axis)
open RicciCoordinates (Mat)
open Chart Atlas

private theorem normSq_matrix (G K : Mat 3) (hk : K.IsSymm) :
    NormalEvolution.normSq G K = ∑ i, ∑ j, ∑ a, ∑ b,
      G⁻¹ i a * G⁻¹ j b * K i j * K a b := by
  rw [NormalEvolution.normSq,Matrix.mul_assoc]
  simp only [NormalEvolution.contract,Matrix.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [hk.apply a b]
  ring

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)
    {z : Model} {χ : OpenPartialHomeomorph N X}

theorem laplacian_spatial (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    NormalEvolution.laplacian (P.G χ) (P.n χ) z =
      Harmonic.laplacian (P.riemannian h ⟨z.1,hz.1⟩)
        (fun x => lapse I g t (F (z.1,x))) (χ.symm z.2) := by
  let s : J := ⟨z.1,hz.1⟩
  have hg := P.riemannian h s
  rw [Harmonic.laplacian,Bochner.laplace_inChart hg.toSmoothMetric hχ (χ.map_target hz.2)
      (P.smooth_spatial_lapse h s),χ.right_inv hz.2,scalarLaplace,
    (hg.chart_metric hχ).metricTrace_eq_sum hz.2 Initial.basis,NormalEvolution.laplacian,
    NormalEvolution.contract]
  have hb (i : Fin 3) : Initial.basis i = axis i := by simp [Initial.basis,axis]
  have he : gram (coefficients χ (P.metric z.1) z.2) Initial.basis = P.G χ z :=
    Harmonic.gram_metricMatrix _ _ _
  rw [he]
  simp only [hb,P.hessian_coefficients h hχ hz]
  rfl

theorem mean_spatial (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    NormalEvolution.contract (P.G χ z) (P.K h χ z) =
      P.mean h ⟨z.1,hz.1⟩ (χ.symm z.2) := by
  let s : J := ⟨z.1,hz.1⟩
  have hg := P.riemannian h s
  rw [P.mean_coordinates h s hχ (χ.map_target hz.2),χ.right_inv hz.2]
  change _ = metricTrace (coefficients χ (P.metric z.1))
    (coefficients χ (P.second h z.1)) z.2
  rw [(hg.chart_metric hχ).metricTrace_eq_sum hz.2 Initial.basis,NormalEvolution.contract]
  have hb (i : Fin 3) : Initial.basis i = axis i := by simp [Initial.basis,axis]
  have he : gram (coefficients χ (P.metric z.1) z.2) Initial.basis = P.G χ z :=
    Harmonic.gram_metricMatrix _ _ _
  rw [he]
  simp only [hb]
  rfl

theorem normSq_spatial (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    NormalEvolution.normSq (P.G χ z) (P.K h χ z) =
      Initial.normSq (P.riemannian h ⟨z.1,hz.1⟩) (P.second h z.1) (χ.symm z.2) := by
  obtain ⟨r,y⟩ := z
  obtain ⟨x,hx,rfl⟩ := χ.surjOn (show y ∈ χ.target from hz.2)
  let s : J := ⟨r,hz.1⟩
  let hg := P.riemannian h s
  let b := coordinateBasis hχ hx Initial.basis
  have he : Initial.inverseGram hg b = (P.G χ (r,χ x))⁻¹ := by
    rw [Initial.inverseGram,show b = _ from rfl,hg.gram_in_chart hχ hx]
    exact congrArg Inv.inv (Harmonic.gram_metricMatrix χ (P.metric r) (χ x))
  have hk (i j) : P.second h r x (b i) (b j) = P.K h χ (r,χ x) i j := by
    simp only [K,Harmonic.metricMatrix,Matrix.of_apply,coefficients_apply hχ hx,
      b,coordinateBasis_apply,Initial.basis,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,axis]
  dsimp only
  rw [χ.left_inv hx,Initial.normSq_components hg _ b,normSq_matrix _ _ (P.gauss_K_symm h hχ hz)]
  simp only [he,hk]

end Curvature.Temporal.Parametrization
