import Curvature.Geometry.Temporal.Gauss.Matrix

/-!
# Contracted Gauss on every parametrized level

For `st:fd010-1:normal-consequences`, the auxiliary adapted chart can
be chosen at a boundary point. Vacuum is used only for the actual
ambient Ricci tensor at the point of the given spacetime.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Chart Atlas

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)

/-- The contracted identity before imposing vacuum. -/
theorem gauss_ricci (s : J) (x : N) (u v : TangentSpace S x) :
    P.electric h s.val x u v =
      (P.riemannian h s).ricciValue x u v -
        h.slab.metric.ricciValue (F (s.val,x))
          (mfderiv S I (ambient F s.val) x u) (mfderiv S I (ambient F s.val) x v) +
      P.mean h s x * P.second h s.val x u v -
        P.second h s.val x u ((P.metric s.val x).inverse (P.second h s.val x v)) := by
  let a := F (s.val,x)
  let χ := chartAt X x
  have hx : x ∈ χ.source := mem_chart_source X x
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := S) x
  have ha := mem_extChartAt_source (I := I) a
  obtain ⟨V,hV⟩ := h.slab.metric.representative_spec a
  have he : inLabels F χ (s.val,χ x) = a := by simp only [inLabels,χ.left_inv hx,a]
  have hz : (s.val,χ x) ∈ region I J F χ a :=
    ⟨⟨s.property,χ.map_source hx⟩,by rw [mem_preimage,he]; exact ha⟩
  have A : MetricRepresentative I g a (inLabels F χ (s.val,χ x))
      (h.slab.metric.representative a) V := by rwa [he]
  have H := P.gauss_coordinates h hχ hz A (differential hχ hx u) (differential hχ hx v)
  dsimp only at H
  rw [P.label_direction s hχ hx ha,P.label_direction s hχ hx ha,
    P.shape_coordinates h s hχ hx,← P.mean_coordinates h s hχ hx,
    ← (Hypersurface.traces_inChart (P.riemannian h s).toSmoothMetric hχ hx).1] at H
  have hn := congrArg (fun p => chartD I a p (normal I g t p)) he
  rw [show chartD I a (inLabels F χ (s.val,χ x)) (normal I g t (inLabels F χ (s.val,χ x))) =
    chartD I a a (normal I g t a) from hn] at H
  simp only [coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,he] at H
  exact H

theorem contracted_gauss (hvac : h.slab.metric.toSmoothMetric.Vacuum)
    (s : J) (x : N) (u v : TangentSpace S x) :
    P.electric h s.val x u v =
      (P.riemannian h s).ricciValue x u v + P.mean h s x * P.second h s.val x u v -
        P.second h s.val x u ((P.metric s.val x).inverse (P.second h s.val x v)) := by
  rw [P.gauss_ricci h]
  have he : h.slab.metric.ricciValue (F (s.val,x))
      (mfderiv S I (ambient F s.val) x u) (mfderiv S I (ambient F s.val) x v) = 0 := by
    rw [SmoothMetric.ricciValue,hvac]
    rfl
  rw [he,sub_zero]

open Sobolev (axis)

theorem contracted_gauss_matrix (hvac : h.slab.metric.toSmoothMetric.Vacuum)
    {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas S ∞ N)
    {z : Model} (hz : z ∈ J.carrier ×ˢ χ.target) (i j : Fin 3) :
    P.electricMatrix h χ z i j =
      ricci (coefficients χ (P.metric z.1)) z.2 (axis i) (axis j) +
      P.mean h ⟨z.1,hz.1⟩ (χ.symm z.2) * P.K h χ z i j -
      (P.K h χ z * (P.G χ z)⁻¹ * P.K h χ z) i j := by
  obtain ⟨r,y⟩ := z
  obtain ⟨x,hx,rfl⟩ := χ.surjOn (show y ∈ χ.target from hz.2)
  let s : J := ⟨r,hz.1⟩
  let L := differential hχ hx
  have he : P.electricMatrix h χ (r,χ x) i j =
      P.electric h r x (L.symm (axis i)) (L.symm (axis j)) :=
    congrArg (fun q => P.electric h r q (L.symm (axis i)) (L.symm (axis j))) (χ.left_inv hx)
  have hs := P.shape_coordinates h s hχ hx (L.symm (axis j))
  rw [show differential hχ hx (L.symm (axis j)) = axis j from L.apply_symm_apply _] at hs
  rw [he,P.contracted_gauss h hvac s,
    (Hypersurface.traces_inChart (P.riemannian h s).toSmoothMetric hχ hx).1,
    ← P.square_matrix h hχ hz]
  dsimp only
  rw [hs,coefficients_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply,χ.left_inv hx]
  simp only [L,ContinuousLinearEquiv.apply_symm_apply,K,Harmonic.metricMatrix,Matrix.of_apply,
    coefficients_apply hχ hx]
  rfl

end Curvature.Temporal.Parametrization
