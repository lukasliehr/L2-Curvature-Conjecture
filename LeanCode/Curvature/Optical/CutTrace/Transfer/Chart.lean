import Curvature.Optical.CutTrace.Rows
import Curvature.Optical.CutIdentities
import Curvature.Geometry.IsometricPullbacks.Derivative

/-!
# Each transported plane is isometric to the full optical cut

For `st:a16-null-curvature:trace`, restrict the given diffeomorphism
at the specified time and level. The incoming time derivative is
irrelevant to this step. Both spatial maps are smooth even at the
caps, by the local representatives of the original chart.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutTrace.Transfer

open Sharp (X)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "S" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,X)
local notation "U" => ClosedData.cylinder 0 s X

abbrev Leaf := (H.d.cutLevel ht).level H.u₀

def point (x : X) : Leaf H ht := ⟨H.x (t,x),(H.slice ht).mapsTo (mem_univ _)⟩

theorem point_val (x : X) : (point H ht x).val = H.x (t,x) := rfl

theorem point_bijective : Function.Bijective (point H ht) := by
  constructor
  · intro x y he
    exact (H.slice ht).injOn (mem_univ _) (mem_univ _) (congrArg Subtype.val he)
  · intro p
    obtain ⟨x,_,hx⟩ := (H.slice ht).surjOn p.property
    exact ⟨x,Subtype.ext hx⟩

def equiv := Equiv.ofBijective (point H ht) (point_bijective H ht)

include ht in
theorem slice_smooth (x : X) (ξ : OpenPartialHomeomorph M E)
    (hξ : ξ ∈ maximalAtlas S ∞ M) (hx : H.x (t,x) ∈ ξ.source) :
    ContDiffAt ℝ ∞ (fun y => ξ (H.x (t,y))) x := by
  have hz : (t,x) ∈ U := ClosedData.mem ht
  obtain ⟨F,Q,ho,hm,hf,he⟩ := H.P.smooth ξ hξ (t,x) (H.on_face hz) hx
  have hl : ContDiff ℝ ∞ (fun y : X => (t,y)) := contDiff_const.prodMk contDiff_id
  apply ((hf.contDiffAt (ho.mem_nhds hm)).comp x hl.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hl.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with y hy
  exact (he ⟨ClosedData.mem ht,hy⟩).symm

theorem point_smooth : letI := ((H.d.cutLevel ht).embedded H.u₀).charted
    ContMDiff R R ∞ (point H ht) := by
  letI := ((H.d.cutLevel ht).embedded H.u₀).charted
  letI := ((H.d.cutLevel ht).embedded H.u₀).manifold
  intro x
  let p := point H ht x
  let A := (((H.d.cutLevel ht).embedded H.u₀).2 p p.property).choose
  have hx : H.x (t,x) ∈ A.chart.source := (((H.d.cutLevel ht).embedded H.u₀).2 p p.property).choose_spec
  let ξ := A.coordinates p
  have hp : p ∈ ξ.source := hx
  have hh : ContMDiffAt R R ∞ (ξ ∘ point H ht) x :=
    (A.project_smooth.contDiffAt.comp x (slice_smooth H ht x A.chart A.smooth hx)).contMDiffAt
  have hξ : ξ ∈ maximalAtlas R ∞ (Leaf H ht) := chart_mem_maximalAtlas p
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hξ (ξ.map_source hp)).comp x hh).congr_of_eventuallyEq
  have hcont : ContinuousAt (fun y => H.x (t,y)) x := by
    have hm : MapsTo (fun y : X => (t,y)) univ H.P.domain := fun _ _ =>
      H.on_face (ClosedData.mem ht)
    exact (H.P.continuous.comp (continuousOn_const.prodMk continuousOn_id) hm).continuousAt univ_mem
  filter_upwards [hcont.preimage_mem_nhds (A.chart.open_source.mem_nhds hx)] with y hy
  exact (ξ.left_inv (show point H ht y ∈ ξ.source from hy)).symm

theorem inverse_smooth : letI := ((H.d.cutLevel ht).embedded H.u₀).charted
    ContMDiff R R ∞ (equiv H ht).symm := by
  letI := ((H.d.cutLevel ht).embedded H.u₀).charted
  letI := ((H.d.cutLevel ht).embedded H.u₀).manifold
  intro p
  let x := (equiv H ht).symm p
  have hx : H.x (t,x) = p.val := congrArg Subtype.val ((equiv H ht).apply_symm_apply p)
  let ξ := chartAt E p.val
  have hξ : ξ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas _
  have hp : p.val ∈ ξ.source := mem_chart_source _ _
  obtain ⟨Y,W,ho,hw,hY,he⟩ := H.inverse ξ hξ (t,x) (ClosedData.mem ht) (by rwa [hx])
  have hm : (t,ξ p.val) ∈ W := by rw [← hx]; exact hw
  have hc : ContMDiffAt R S ∞ (fun q : Leaf H ht => ξ q.val) p :=
    (contMDiffAt_of_mem_maximalAtlas hξ hp).comp p (((H.d.cutLevel ht).embedded H.u₀).inclusion_smooth p)
  have hl : ContMDiffAt R 𝓘(ℝ,ℝ × E) ∞ (fun q : Leaf H ht => (t,ξ q.val)) p :=
    ((contDiff_const (c := t)).prodMk (contDiff_id (E := E))).contMDiff.contMDiffAt.comp p hc
  apply ((hY.contDiffAt (ho.mem_nhds hm)).contMDiffAt.comp p hl).congr_of_eventuallyEq
  filter_upwards [hl.continuousAt.preimage_mem_nhds (ho.mem_nhds hm),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ξ.open_source.mem_nhds hp)] with q hq hq'
  let y := (equiv H ht).symm q
  have hy : H.x (t,y) = q.val := congrArg Subtype.val ((equiv H ht).apply_symm_apply q)
  have hw' : H.P.ΦIn ξ (t,y) ∈ W := by
    change (t,ξ (H.x (t,y))) ∈ W
    rw [hy]
    exact hq
  have h := he (t,y) (ClosedData.mem ht) (by rwa [hy]) hw'
  change Y (t,ξ (H.x (t,y))) = y at h
  rw [hy] at h
  exact h.symm

def diffeo : letI := ((H.d.cutLevel ht).embedded H.u₀).charted
    X ≃ₘ^∞⟮R,R⟯ Leaf H ht :=
  letI := ((H.d.cutLevel ht).embedded H.u₀).charted
  { toEquiv := equiv H ht
    contMDiff_toFun := point_smooth H ht
    contMDiff_invFun := inverse_smooth H ht }

end Curvature.Optical.CutTrace.Transfer
