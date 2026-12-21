import Curvature.Geometry.FoliatedMetric
import Curvature.Geometry.LapseEquation.Evolution
import Curvature.Hypersurface.SignedTraces

/-!
# Geometric meaning of the evolving tensors

Every leaf of the product manifold is a signed embedded hypersurface.
Its second form, shape operator, mean curvature, squared norm and
electric form give precisely the chart quantities in `sc:geometry:lapse`.
-/

open Filter Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalFoliation.Data
open Atlas Chart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}
    {x : M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

theorem embedded (s : I) : Hypersurface.Embedded (E := E) (F := ℝ × E) d.metric
    (fun x => (s,x)) (fun x => d.T (s,x)) (-1) := by
  refine ⟨d.smooth,leaf_smoothEmbedding s,by rw [finrank_prod,finrank_self,add_comm],
    by norm_num,?_,?_,fun _ => d.unit _,d.orthogonal s⟩
  · rw [d.leaf_metric]
    exact (d.riemannian s s.property).positive
  · intro P
    have hc : ContDiffOn ℝ ∞ (vectorCoords P.ψ d.T) P.ψ.target := by
      simpa only [preimage_univ,inter_univ] using
        vectorCoords_regularOn P.hψ (by simp) isOpen_univ d.T_smooth.contMDiffOn
    apply (hc.comp P.L.contDiff.contDiffOn P.maps_target).congr
    intro y hy
    obtain ⟨p,hp,rfl⟩ := P.χ.surjOn hy
    rw [P.coords_apply hp,Function.comp_apply,← P.coord p hp,vectorCoords_apply P.hψ (P.maps hp)]

theorem second_eq (s : I) : d.second s = (d.embedded s).form := by
  rw [second,dif_pos s.property]
  rfl

def H (q : I × M) : ℝ := (d.embedded q.1).mean q.2

def kSquared (q : I × M) : ℝ := (d.embedded q.1).normSq q.2

theorem shape_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (s : I) (hx : x ∈ χ.source) (v : TangentSpace S x) :
    differential hχ hx ((d.embedded s).shape x v) =
      shape (d.spatialIn χ) (k (d.lapseIn χ) (coefficients (box t χ) d.metric)) (s,χ x)
        (differential hχ hx v) := by
  let B := d.block t hχ
  have hz : ((s : ℝ),χ x) ∈ (I : Set ℝ) ×ˢ χ.target := ⟨s.property,χ.map_source hx⟩
  apply (B.spatial_invertible hz).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [B.shape_lower hz,← d.second_inChart t hχ s.property (χ.map_source hx)]
  have he := (d.embedded s).shape_lower x v ((differential hχ hx).symm w)
  rw [d.leaf_metric,← d.second_eq] at he
  change coefficients χ (d.h s) (χ x) (differential hχ hx ((d.embedded s).shape x v)) w = _
  rw [coefficients_apply hχ hx,coefficients_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact he

theorem H_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    d.H (s,x) = mean (d.spatialIn χ)
      (k (d.lapseIn χ) (coefficients (box t χ) d.metric)) (s,χ x) := by
  letI := tangent_finite S x
  let Q := shape (d.spatialIn χ) (k (d.lapseIn χ) (coefficients (box t χ) d.metric)) (s,χ x)
  have he : (differential hχ hx).toLinearEquiv.conj ((d.embedded s).shape x) = Q.toLinearMap := by
    apply LinearMap.ext
    intro u
    obtain ⟨v,rfl⟩ := (differential hχ hx).surjective u
    rw [LinearEquiv.conj_apply_apply]
    change differential hχ hx ((d.embedded s).shape x
      ((differential hχ hx).symm (differential hχ hx v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact d.shape_inChart t hχ s hx v
  change (d.embedded s).mean x = traceL Q
  rw [Hypersurface.Embedded.mean,← LinearMap.trace_conj' _ (differential hχ hx).toLinearEquiv,
    he,traceL_apply]

theorem kSquared_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) (s : I) (hx : x ∈ χ.source) :
    d.kSquared (s,x) = normSq (d.spatialIn χ)
      (k (d.lapseIn χ) (coefficients (box t χ) d.metric)) (s,χ x) := by
  letI := tangent_finite S x
  let Q := shape (d.spatialIn χ) (k (d.lapseIn χ) (coefficients (box t χ) d.metric)) (s,χ x)
  have he : (differential hχ hx).toLinearEquiv.conj
      (((d.embedded s).shape x).comp ((d.embedded s).shape x)) = (Q.comp Q).toLinearMap := by
    apply LinearMap.ext
    intro u
    obtain ⟨v,rfl⟩ := (differential hχ hx).surjective u
    rw [LinearEquiv.conj_apply_apply]
    change differential hχ hx ((d.embedded s).shape x ((d.embedded s).shape x
      ((differential hχ hx).symm (differential hχ hx v)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,d.shape_inChart t hχ s hx,d.shape_inChart t hχ s hx]
    rfl
  change (d.embedded s).normSq x = traceL (Q.comp Q)
  rw [Hypersurface.Embedded.normSq,← LinearMap.trace_conj' _ (differential hχ hx).toLinearEquiv,
    he,traceL_apply]

theorem electric_inChart (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (s : I) (hx : x ∈ χ.source) (u v : TangentSpace S x) :
    (d.embedded s).electric x u v =
      electric (d.lapseIn χ) (coefficients (box t χ) d.metric) (s,χ x)
        (differential hχ hx u) (differential hχ hx v) := by
  have hp : (s,x) ∈ (box t χ).source := ⟨by rw [time_source]; trivial,hx⟩
  rw [Hypersurface.Embedded.electric,d.smooth.four_inChart (box_atlas t hχ) hp,
    d.T_coordinates t hχ hp,leaf_deriv,leaf_deriv,box_deriv t hχ hp,box_deriv t hχ hp]
  rfl

end Curvature.NormalFoliation.Data
