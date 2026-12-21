import Curvature.Registration.Crossing.Common.Basic
import Curvature.Registration.Identification.Chart
import Curvature.Registration.GaugeUniqueness

/-!
# Domain of the comparison at the actual cut

For step 4 of `sc:registration:crossing-cap` use the entire open
neighbourhood of the cap in which the comparison gauge is defined.
Only its intersection with the lower cone will be isometric.
-/

open Filter Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (spacetime)
open Temporal (Model)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {e : OpenPartialHomeomorph M Model}
    {D : Gauge.Map} {p : M} {z : Model} {b r C δ : ℝ}

def Zdomain (e : OpenPartialHomeomorph M Model) (D : Gauge.Map) : Set M :=
  e.source ∩ (spacetime ∘ e) ⁻¹' D.source

theorem Zdomain_open (e : OpenPartialHomeomorph M Model) (D : Gauge.Map) :
    IsOpen (Zdomain e D) :=
  (spacetime.continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage
    e.open_source D.open_source

theorem Zdomain_symm (hz : z ∈ e.target) (hd : spacetime z ∈ D.source) :
    e.symm z ∈ Zdomain e D :=
  ⟨e.map_target hz,by rwa [mem_preimage,Function.comp_apply,e.right_inv hz]⟩

theorem cone_near {x : Einstein.X} (hx : x ∈ Gauge.cone b r C δ) (ht : x 0 < b) :
    Gauge.cone b r C δ ∈ 𝓝 x := by
  have hc : Continuous (fun w : Einstein.X => w 0) :=
    (EuclideanSpace.proj 0 : Einstein.X →L[ℝ] ℝ).continuous
  have hs : Continuous Einstein.spacePart := continuous_snd.comp spacetime.symm.continuous
  filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds hx.1 ht),
    (isOpen_lt hs.norm (continuous_const.sub (continuous_const.mul
      (continuous_const.sub hc)))).eventually_mem hx.2.2] with y hy h
  exact ⟨hy.1,hy.2.le,h⟩

/-- On an open subset of the manifold interior, the preferred chart
already provides the ambient germ used by the normal-line theorem. -/
theorem smoothAt_interior [IsManifold I ∞ M] {W : Set M} {f : M → Einstein.X}
    (ho : IsOpen W) (hf : ContMDiffOn I 𝓘(ℝ,Einstein.X) ∞ f W)
    (hp : p ∈ W) (hi : I.IsInteriorPoint p) : Identification.SmoothAt I f p := by
  let α := extChartAt I p
  let U := interior α.target ∩ α.symm ⁻¹' W
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ α.symm (interior α.target) :=
    (contMDiffOn_extChartAt_symm _).mono interior_subset
  have hu : IsOpen U := hc.continuousOn.isOpen_inter_preimage isOpen_interior ho
  have hs : ContDiffOn ℝ ∞ (f ∘ α.symm) U :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (hc.mono inter_subset_left) inter_subset_right)
  refine ⟨f ∘ α.symm,U,hu,⟨I.isInteriorPoint_iff.mp hi,?_⟩,hs,?_,?_⟩
  · rw [mem_preimage,α.left_inv (mem_extChartAt_source p)]
    exact hp
  · rw [extChartAt_model_space_eq_id]
    exact fun _ _ _ => mem_univ _
  · rw [extChartAt_model_space_eq_id]
    intro q hq _
    change f (α.symm (α q)) = f q
    rw [α.left_inv hq]

end Curvature.Registration.Crossing
