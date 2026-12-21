import Curvature.Geometry.Temporal.Leaf
import Curvature.Geometry.Temporal.Regularity.Frame

/-!
# Pulling back the geometric second form

Definitions 137.2 and 10.47. The covariant derivative along a leaf
commutes with reparametrization. The coordinate formula uses just one
open representative of the ambient metric and holds on either face.

See `st:classical-assembly:setting`, `st:fd010-1:normal-data`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

open Hypersurface Chart

namespace Parametrization

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

variable [IsManifold S ∞ N] (P : Parametrization I g J t F)

include P in
theorem spacelike (s : J) :
    Hypersurface.Spacelike (E := X) g (ambient F s.val)
      (fun x => normal I g t (F (s.val,x))) h.slab.orientation where
  spatial_dim := h.slab.spatial
  ambient_dim := h.slab.dimension
  atlas := h.atlas
  ambient := h.slab.metric
  embedding := P.leaf_embedding s
  smooth := P.smooth s.val s.property
  positive := P.positive h s
  normal_smooth a := (h.normal_smooth s a).comp (P.map_smooth h s).contMDiffOn (fun _ hx => hx)
  unit x := h.slab.unit _
  normal x u := by
    rw [P.tangent h s x]
    exact h.slab.metric.normal_orthogonal (h.slab.dt_slice s (P.map s x) (mfderiv S S (P.map s) x u))
  future x := h.slab.normal_future _

omit [IsManifold S ∞ N] in
theorem derivative_pullback (s : J) (x : N) (u : TangentSpace S x) :
    derivativeAlong S I h.slab.metric.toSmoothMetric (ambient F s.val)
      (fun y => normal I g t (F (s.val,y))) x u =
    derivativeAlong S I h.slab.metric.toSmoothMetric (inclusion J t s)
      (fun p => normal I g t p.val) (P.map s x) (mfderiv S S (P.map s) x u) := by
  let a := F (s.val,x)
  let Y := fun p : Leaf J t s => chartD I a p.val (normal I g t p.val)
  have hy : MDifferentiableAt S 𝓘(ℝ,E) Y (P.map s x) := by
    have hm : P.map s x ∈ inclusion J t s ⁻¹' (extChartAt I a).source :=
      mem_extChartAt_source a
    exact ((h.normal_smooth s a).contMDiffAt
      (((isOpen_extChartAt_source a).preimage (h.slab.smooth s).continuous).mem_nhds hm)
      ).mdifferentiableAt (by simp)
  have hd : mfderiv S 𝓘(ℝ,E) (fun y => chartD I a (F (s.val,y)) (normal I g t (F (s.val,y)))) x =
      (mfderiv S 𝓘(ℝ,E) Y (P.map s x)).comp (mfderiv S S (P.map s) x) :=
    mfderiv_comp _ hy ((P.map_smooth h s).mdifferentiable (by simp) _)
  dsimp only [derivativeAlong]
  erw [hd,P.tangent h s x]
  rfl

omit [IsManifold S ∞ N] in
theorem second_pullback (s : J) :
    P.second h s.val = inducedField S S (P.map s) (h.spacelike s).k := by
  funext x
  ext u v
  rw [P.second_apply,inducedField_apply,(h.spacelike s).k_apply,P.derivative_pullback h s x,
    P.tangent h s x]
  rfl

theorem label_second {z : Model} {χ : OpenPartialHomeomorph N X} {a : M}
    (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    {G : E → Form E} {U : Set E} (A : MetricRepresentative I g a (inLabels F χ z) G U)
    (u v : X) :
    let B := fun y => chartD I a (inLabels F χ (z.1,y)) (normal I g t (inLabels F χ (z.1,y)))
    let y := extChartAt I a (inLabels F χ z)
    Atlas.coefficients χ (P.second h z.1) z.2 u v =
      -G y (fderiv ℝ B z.2 u + christoffel G y (labelD I F χ a z u) (B z.2))
        (labelD I F χ a z v) := by
  intro B y
  let s : J := ⟨z.1,hz.1.1⟩
  have hc := (contMDiffAt_symm_of_mem_maximalAtlas hχ hz.1.2).mdifferentiableAt (by simp)
  have hd := (P.spacelike h s).derivative_chart (ψ := χ.symm) (x := z.2)
    (a := a) (G := G) (V := U) hc A u
  change P.second h s.val (χ.symm z.2) (mfderiv S S χ.symm z.2 u)
    (mfderiv S S χ.symm z.2 v) = _
  rw [P.second_apply]
  have hdv := (P.spacelike h s).position_deriv (ψ := χ.symm) (x := z.2) (a := a) hc A.source v
  exact ((congrArg Neg.neg (A.eval A.source A.mem _ _)).symm.trans
    (congrArg Neg.neg (congrArg₂ (fun r w => G y r w) hd hdv.symm)))

end Parametrization
end Curvature.Temporal
