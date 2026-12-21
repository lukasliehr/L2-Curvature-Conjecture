import Curvature.Geometry.Temporal.Acceleration.Normal
import Curvature.Geometry.ConnectionCoordinates

/-!
# Intrinsic acceleration and time derivative of the moving frame

For `st:fd010-1:normal-velocity`, the section attached to each fixed
coordinate axis is the differential of the spatial immersion. Its
covariant time derivative is obtained from the component equation in any
ambient chart. The spatial derivative of the unit normal is taken with
the pullback connection along the actual immersion.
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

/-- A spatial coordinate vector transported by the immersion. -/
def frame (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X)
    (i : Fin 3) (z : ℝ × N) : TangentSpace I (F z) :=
  mfderiv S I (ambient F z.1) z.2 (constantField χ (axis i) z.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem axis_coords (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source) (i : Fin 3) :
    differential hχ hx (constantField χ (axis i) x) = axis i := by
  rw [← vectorCoords_apply hχ hx]
  exact constantField_coords hχ (axis i) (χ.map_source hx)

omit [FiniteDimensional ℝ E] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem frame_coords (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (ha : F (s,x) ∈ (extChartAt I a).source) (i : Fin 3) :
    chartD I a (F (s,x)) (P.frame χ i (s,x)) = P.e χ a i (s,χ x) := by
  have he := P.label_direction ⟨s,hs⟩ hχ hx ha (constantField χ (axis i) x)
  rw [axis_coords hχ hx] at he
  exact he.symm

include h in
theorem frame_lapse (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (i : Fin 3) :
    mvfderiv S (lapse I g t ∘ ambient F s) x (constantField χ (axis i) x) =
      part (space i) (P.n χ) (s,χ x) := by
  rw [← vectorCoords_action hχ hx (P.lapse_mdifferentiable h hs x),
    vectorCoords_apply hχ hx,axis_coords hχ hx,P.lapse_direction h hχ hs hx]

theorem frame_normal (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hG : MetricRepresentative I g a (F (s,x)) G U) (i : Fin 3) :
    chartD I a (F (s,x))
      (Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (fun y => F (s,y))
        (fun y => normal I g t (F (s,y))) x (constantField χ (axis i) x)) =
      part (space i) (P.T χ a) (s,χ x) +
        christoffel G (extChartAt I a (F (s,x))) (P.e χ a i (s,χ x)) (P.T χ a (s,χ x)) := by
  let V := fun y => chartD I a (F (s,y)) (normal I g t (F (s,y)))
  let Z := V ∘ χ.symm
  let D := Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (fun y => F (s,y))
    (fun y => normal I g t (F (s,y)))
  let H := P.spacelike h ⟨s,hs⟩
  have hc := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
    (by simp)
  have he : MetricRepresentative I g a (ambient F s (χ.symm (χ x))) G U := by
    rw [χ.left_inv hx]; exact hG
  have hm := H.derivative_chart (ψ := χ.symm) (x := χ x) hc he (axis i)
  have hf : MDifferentiableAt S 𝓘(ℝ,E) V (χ.symm (χ x)) := by
    rw [χ.left_inv hx]
    exact ((H.normal_smooth a).contMDiffAt (H.smooth.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' hG.source))).mdifferentiableAt (by simp)
  have hd : part (space i) (P.T χ a) (s,χ x) = fderiv ℝ Z (χ x) (axis i) := by
    rw [space,Parameter.part_space]
    exact (mdifferentiableAt_iff_differentiableAt.mp (hf.comp (χ x) hc)).lineDeriv_eq_fderiv
  have hax : mfderiv S S χ.symm (χ x) (axis i) = constantField χ (axis i) x := by
    change (differential hχ hx).symm (axis i) = _
    apply (differential hχ hx).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,axis_coords hχ hx]
  let Q := fun y => chartD I a (F (s,y)) (D y (constantField χ (axis i) x))
  rw [hd]
  refine (congrArg Q (χ.left_inv hx).symm).trans ?_
  have h₁ : Q (χ.symm (χ x)) =
      fderiv ℝ Z (χ x) (axis i) + christoffel G (extChartAt I a (F (s,χ.symm (χ x))))
        (P.e χ a i (s,χ x)) (P.T χ a (s,χ x)) := by
    dsimp only at hm
    rw [hax] at hm
    exact hm
  rw [h₁]
  exact congrArg (fun y => fderiv ℝ Z (χ x) (axis i) +
    christoffel G (extChartAt I a (F (s,y))) (P.e χ a i (s,χ x)) (P.T χ a (s,χ x))) (χ.left_inv hx)

theorem timeD_frame (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hG : MetricRepresentative I g a (F (s,x)) G U) (i : Fin 3)
    (hY : HasDerivWithinAt (fun r => P.e χ a i (r,χ x))
      (part (space i) (P.n χ) (s,χ x) • P.T χ a (s,χ x) +
        P.n χ (s,χ x) • (part (space i) (P.T χ a) (s,χ x) +
          christoffel G (extChartAt I a (F (s,x))) (P.e χ a i (s,χ x)) (P.T χ a (s,χ x))) -
        christoffel G (extChartAt I a (F (s,x))) (P.n χ (s,χ x) • P.T χ a (s,χ x))
          (P.e χ a i (s,χ x))) J.carrier s) :
    P.timeD h (P.frame χ i) s x =
      mvfderiv S (lapse I g t ∘ ambient F s) x (constantField χ (axis i) x) • normal I g t (F (s,x)) +
      lapse I g t (F (s,x)) •
        Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (fun y => F (s,y))
          (fun y => normal I g t (F (s,y))) x (constantField χ (axis i) x) := by
  have he : (fun r => chartD I a (F (r,x)) (P.frame χ i (r,x))) =ᶠ[𝓝[J.carrier] s]
      fun r => P.e χ a i (r,χ x) := by
    filter_upwards [self_mem_nhdsWithin,(P.curve_continuous x s hs).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds' hG.source)] with r hr ha
    exact P.frame_coords hχ hr hx ha i
  apply (chartD_invertible I hG.source).injective
  rw [P.timeD_chart h _ hs hG (hY.congr_of_eventuallyEq_of_mem he hs),
    P.frame_coords hχ hs hx hG.source,← P.velocity_coords hx a s,sub_add_cancel,
    map_add,map_smul,map_smul,P.frame_lapse h hχ hs hx,P.frame_normal h hχ hs hx hG,
    P.normal_coords hx a s]
  simp only [n,inLabels,χ.left_inv hx]

end Curvature.Temporal.Parametrization
