import Curvature.Bel.OpenData
import Curvature.Measure.ChartDensity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Exceptional points on the input graph

Lemma 19.43 (`st:fd021-1:graph-input`). Restrict the defining function
to the given graph. Its regular zero set is null for the induced volume,
so its differential vanishes a.e. on the face even when the face has
empty interior in the graph. The graph boundary is also null.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Bel.GraphInput

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

local notation "I" => R.graph.I
local notation "I₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Γ" => R.graph.points
local notation "j" => (Subtype.val : Γ → ChartPoint)
local notation "D₀" => A.data.face c.graph
local notation "μ" => R.graph.spacelike.toSmoothMetric.volumeMeasure e

private theorem nonzero_open {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {J : ModelWithCorners ℝ ChartSpace H} [IsManifold J ∞ M]
    {U : Set M} {f : M → ℝ} (ho : IsOpen U) (hf : ContMDiffOn J 𝓘(ℝ,ℝ) ∞ f U) :
    IsOpen {p ∈ U | mfderiv J 𝓘(ℝ,ℝ) f p ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨v,hv⟩ : ∃ v, mfderiv J 𝓘(ℝ,ℝ) f p v ≠ 0 := by
    by_contra! h
    exact hp.2 (ContinuousLinearMap.ext h)
  let V (x : M) : TangentBundle J M := ⟨x,FiberBundle.extend ChartSpace v x⟩
  have hc : ContinuousAt V p :=
    (FiberBundle.contMDiffAt_extend (k := ∞) J ChartSpace v).continuousAt
  have hh : ContinuousOn (fun z : TangentBundle J M =>
      mfderivWithin J 𝓘(ℝ,ℝ) f U z.1 z.2)
      ((fun z : TangentBundle J M => z.1) ⁻¹' U) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ,ℝ)).continuous.comp_continuousOn
      (hf.continuousOn_tangentMapWithin (by simp) ho.uniqueMDiffOn)
  have he : ContinuousAt (fun x => mfderivWithin J 𝓘(ℝ,ℝ) f U x
      (FiberBundle.extend ChartSpace v x)) p :=
    (hh.continuousAt (x := V p)
      ((ho.preimage (FiberBundle.continuous_proj ChartSpace (TangentSpace J))).mem_nhds hp.1)).comp hc
  have hn : mfderivWithin J 𝓘(ℝ,ℝ) f U p (FiberBundle.extend ChartSpace v p) ≠ 0 := by
    rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hp.1),FiberBundle.extend_apply_self]
    exact hv
  filter_upwards [ho.mem_nhds hp.1,he.eventually (isOpen_ne.mem_nhds hn)] with x hx hne
  refine ⟨hx,fun hz => hne ?_⟩
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hx),hz]
  rfl

theorem chart_density (R : Region) : HasChartDensity (n := 2) R.graph.I
    (R.graph.spacelike.toSmoothMetric.volumeMeasure e) := by
  intro p
  let C := MetricCoordinates.preferred R.graph.I p
  exact ⟨fun x => ENNReal.ofReal (C.density e _ x),fun U hu hs =>
    R.graph.spacelike.toSmoothMetric.volumeMeasure_chart e C hu hs⟩

theorem graph_boundary_null (R : Region) :
    (R.graph.spacelike.toSmoothMetric.volumeMeasure e) (R.graph.I.boundary R.graph.points) = 0 := by
  letI : IsManifold R.graph.I ∞ {x // x ∈ R.graph.points} := R.graph.manifold
  exact (chart_density R).boundary

/-- Preimage of the closed input face in the actual graph. -/
def face : Set Γ := j ⁻¹' D₀

theorem measurable_face : MeasurableSet (face A) :=
  (A.data.compact_face c.graph).measurableSet.preimage measurable_subtype_coe

theorem face_subset : D₀ ⊆ Γ := by
  rw [A.face_graph]
  exact inter_subset_right.trans R.initial_subset

theorem compact_face : IsCompact (face A) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [face,Subtype.image_preimage_coe,inter_eq_right.mpr (face_subset A)]
  exact A.data.compact_face c.graph

def restriction : Γ → ℝ := A.data.f c.graph ∘ j

def exceptional : Set Γ :=
  {p ∈ (face A) | mfderiv I 𝓘(ℝ,ℝ) (restriction A) p ≠ 0}

theorem exceptional_null : MeasurableSet (exceptional A) ∧ μ (exceptional A) = 0 := by
  letI : IsManifold R.graph.I ∞ {x // x ∈ R.graph.points} := R.graph.manifold
  let W := j ⁻¹' A.data.W c.graph
  have ho : IsOpen W := (A.data.openW _).preimage continuous_subtype_val
  have hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (restriction A) W :=
    (contMDiffOn_iff_contDiffOn.mpr (A.data.smooth c.graph)).comp R.graph.smooth.contMDiffOn
      (fun _ hx => hx)
  have hs : (face A) ⊆ W := fun _ hx => A.data.Z_sub c.graph hx.2
  have he : (exceptional A) = (face A) ∩ {p ∈ W | mfderiv I 𝓘(ℝ,ℝ) (restriction A) p ≠ 0} := by
    ext p
    exact and_congr_right fun hp => (and_iff_right (hs hp)).symm
  have hm' : MeasurableSet (exceptional A) := by
    rw [he]
    exact (measurable_face A).inter (nonzero_open ho hf).measurableSet
  exact ⟨hm',regular_zero (chart_density R) ho hf hm'
    (fun p hp => ⟨hs hp.1,hp.1.2.2,hp.2⟩)⟩

/-- Outside the exceptional set the ambient differential kills every
tangent direction of the prescribed graph. -/
theorem annihilates {p : Γ} (hp : p ∈ (face A)) (hn : p ∉ (exceptional A)) :
    (fderiv ℝ (A.data.f c.graph) p.val).comp (mfderiv I I₄ j p) = 0 := by
  have hf := ((A.data.smooth c.graph).contDiffAt ((A.data.openW _).mem_nhds
    (A.data.Z_sub c.graph hp.2))).differentiableAt (by simp)
  have he := mfderiv_comp p hf.mdifferentiableAt (R.graph.smooth.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at he
  exact he.symm.trans (by_contra fun h => hn ⟨hp,h⟩)

end Curvature.Bel.GraphInput
