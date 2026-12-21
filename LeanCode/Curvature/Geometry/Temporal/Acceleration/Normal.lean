import Curvature.Geometry.Temporal.ProperTime
import Curvature.Geometry.Temporal.Notation
import Curvature.Geometry.Temporal.Gauss.Contractions
import Curvature.Harmonic.Laplacian

/-!
# The lapse gradient in any label chart

For `st:fd010-1:normal-velocity`, the double sum in the normal
component equation is the actual pushforward of the gradient by the
spatial immersion. Both the domain and codomain use tangent spaces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Chart Atlas
open Sobolev (axis)
open AlongMap (part)
open NormalEvolution (space)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ,X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    {a : M} {G : E → Form E} {U : Set E}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem normal_coords (hx : x ∈ χ.source) (a : M) (s : ℝ) :
    P.T χ a (s,χ x) = chartD I a (F (s,x)) (normal I g t (F (s,x))) :=
  congrArg (fun y => chartD I a (F (s,y)) (normal I g t (F (s,y)))) (χ.left_inv hx)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem velocity_coords (hx : x ∈ χ.source) (a : M) (s : ℝ) :
    P.n χ (s,χ x) • P.T χ a (s,χ x) = chartD I a (F (s,x)) (normalVelocity I g t (F (s,x))) := by
  rw [P.normal_coords hx a s,normalVelocity,map_smul]
  simp only [n,inLabels,χ.left_inv hx]

include h in
theorem lapse_direction (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (i : Fin 3) :
    part (space i) (P.n χ) (s,χ x) =
      fderiv ℝ ((lapse I g t ∘ ambient F s) ∘ χ.symm) (χ x) (axis i) := by
  rw [space,Parameter.part_space]
  exact ((P.lapse_smooth h hχ s hs).contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hx))).differentiableAt (by simp)
    |>.lineDeriv_eq_fderiv

include h in
theorem gradient_sum (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) :
    differential hχ hx (gradient S (P.metric s) (lapse I g t ∘ ambient F s) x) =
      ∑ i, ∑ j, ((P.G χ (s,χ x))⁻¹ i j * part (space i) (P.n χ) (s,χ x)) • axis j := by
  let hg := (P.riemannian h ⟨s,hs⟩).toSmoothMetric
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := gradient S (P.metric s) (lapse I g t ∘ ambient F s)
  change differential hχ hx (L x) = _
  rw [← vectorCoords_apply hχ hx L,← b.sum_repr (vectorCoords χ L (χ x)),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he := Harmonic.gradient_formula hg hχ hx (P.lapse_mdifferentiable h hs x) b i
  have hb (j) : b j = axis j := by simp [b,axis]
  have hsym (i j) : (gram (coefficients χ (P.metric s) (χ x)) b)⁻¹ i j =
      (gram (coefficients χ (P.metric s) (χ x)) b)⁻¹ j i :=
    (hg.chart_metric hχ).inverse_gram_symm (χ.map_source hx) b i j
  rw [show b.repr (vectorCoords χ L (χ x)) i = _ from he,Finset.sum_smul,hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.lapse_direction h hχ hs hx,hb,hsym i j,Harmonic.gram_metricMatrix]

include h in
theorem push_gradient (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (ha : F (s,x) ∈ (extChartAt I a).source) :
    chartD I a (F (s,x)) (mfderiv S I (ambient F s) x
      (gradient S (P.metric s) (lapse I g t ∘ ambient F s) x)) =
      ∑ i, ∑ j, ((P.G χ (s,χ x))⁻¹ i j * part (space i) (P.n χ) (s,χ x)) •
        P.e χ a j (s,χ x) := by
  rw [← P.label_direction ⟨s,hs⟩ hχ hx ha,P.gradient_sum h hχ hs hx]
  simp only [map_sum,map_smul]

theorem timeD_normal_chart (_hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hG : MetricRepresentative I g a (F (s,x)) G U) :
    chartD I a (F (s,x)) (P.timeD h (fun z => normal I g t (F z)) s x) =
      Parameter.time J.carrier (P.T χ a) (s,χ x) +
        christoffel G (extChartAt I a (F (s,x)))
          (P.n χ (s,χ x) • P.T χ a (s,χ x)) (P.T χ a (s,χ x)) := by
  obtain ⟨v,hv⟩ := P.normal_time_derivative h hs x a hG.source
  have he : Parameter.time J.carrier (P.T χ a) (s,χ x) = v := by
    have H : HasDerivWithinAt (fun r => P.T χ a (r,χ x)) v J.carrier s :=
      hv.congr (fun r _ => P.normal_coords hx a r) (P.normal_coords hx a s)
    exact H.derivWithin (J.uniqueDiff _ hs)
  rw [he,P.velocity_coords hx a s,P.normal_coords hx a s]
  exact P.timeD_chart h _ hs hG hv

theorem timeD_normal (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier) (hx : x ∈ χ.source)
    (hG : MetricRepresentative I g a (F (s,x)) G U)
    (hY : HasDerivWithinAt (fun r => P.T χ a (r,χ x))
      ((∑ i, ∑ j, ((P.G χ (s,χ x))⁻¹ i j * part (space i) (P.n χ) (s,χ x)) •
          P.e χ a j (s,χ x)) -
        christoffel G (extChartAt I a (F (s,x)))
          (P.n χ (s,χ x) • P.T χ a (s,χ x)) (P.T χ a (s,χ x))) J.carrier s) :
    P.timeD h (fun z => normal I g t (F z)) s x =
      mfderiv S I (ambient F s) x (gradient S (P.metric s) (lapse I g t ∘ ambient F s) x) := by
  apply (chartD_invertible I hG.source).injective
  rw [P.timeD_normal_chart h hχ hs hx hG,P.push_gradient h hχ hs hx hG.source]
  exact (congrArg (· + _) (hY.derivWithin (J.uniqueDiff _ hs))).trans (sub_add_cancel _ _)

end Curvature.Temporal.Parametrization
