import Curvature.Graph.Heights.Locality
import Curvature.Graph.Heights.Translation.Geometry

/-!
# The equation outside a local translation

For Lemma 28.24 the translation is supported in a compact subset
of the label ball. The complement of that compact set is open and
contains the boundary. Locality applies there in every working chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Graph.SmoothMap
noncomputable section

namespace Curvature.Graph.Heights
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (Index label working read)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S} (P : Ball S i)
    {Λ δ : ℝ} {D : JacobiData Y} {hd : δ ∈ Ico (-1/2:ℝ) 0}
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    {d : D.Member hg k} {U : Set (Rectangle.Domain (D.core.XSpace δ))}
    {F : Rectangle.Domain (D.core.XSpace δ) → d.atlas.Y δ}
    (e : Equation S D hd d U F) {s : ℝ} {u v : D.core.XSpace δ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Ball

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [IsManifold I ∞ Y] [T2Space Y] in
theorem inner_support :
    (label S i).symm '' tsupport P.η ⊆ P.patch :=
  image_subset_iff.mpr fun _ hx => P.symm_mem (P.support_η hx)

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [IsManifold I ∞ Y] in
theorem outside_open : IsOpen ((label S i).symm '' tsupport P.η)ᶜ :=
  (P.compact_η.image_of_continuousOn ((label S i).continuousOn_symm.mono
    (P.support_η.trans P.subset_target))).isClosed.isOpen_compl

omit [ConnectedSpace Y] [T2Space Y] in
theorem agree_on_ball {f : Y → ℝ} {a : X → ℝ} (hf : read S i f =ᵐ[P.μ] a) :
    ∀ᵐ y ∂Harmonic.volumeMeasure hg, y ∈ P.patch → f y = P.extend a y := by
  let c := label S i
  have hh : ∀ᵐ y ∂(Harmonic.volumeMeasure hg).restrict c.source,
      y ∈ P.patch → f y = P.extend a y := by
    refine (Weighted.Elliptic.chart_ae hg (Labels.label_atlas S i)).mpr ?_
    filter_upwards [ae_restrict_mem c.open_target.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' P.O.isOpen.measurableSet).mp hf)] with x hx he hp
    have hm : x ∈ P.O := by
      have h' : c (c.symm x) ∈ P.O := hp.2
      rwa [c.right_inv hx] at h'
    rw [P.extend_symm _ hm]
    exact he hm
  filter_upwards [(ae_restrict_iff' c.open_source.measurableSet).mp hh] with y hy hp
  exact hy hp.1 hp

end Ball

namespace Equation

include e in
theorem supported_on_ball (hu : Rectangle.pair s u ∈ U) (hv : Rectangle.pair s v ∈ U)
    (hz : F (Rectangle.pair s v) = 0)
    (he : ∀ y ∉ (label S i).symm '' tsupport P.η, rep D hd d u y = rep D hd d v y)
    {a : X → ℝ} (ha : read S i (d.atlas.yRepr δ (F (Rectangle.pair s u))) =ᵐ[P.μ] a) :
    d.atlas.yRepr δ (F (Rectangle.pair s u)) =ᵐ[d.atlas.μ] P.extend a := by
  have hh := e.locality hu hv P.outside_open (fun y hy => he y hy)
  rw [hz] at hh
  have h₀ : d.atlas.yRepr δ 0 =ᵐ[d.atlas.μ] 0 := by
    simpa only [zero_smul] using d.atlas.y_smul δ 0 0
  filter_upwards [P.agree_on_ball (hg := hg) ha,h₀,
    (ae_restrict_iff' P.outside_open.measurableSet).mp hh] with y h₁ h₂ h₃
  by_cases hy : y ∈ P.patch
  · exact h₁ hy
  rw [P.extend_off _ hy]
  exact (h₃ (fun h => hy (P.inner_support h))).trans h₂

end Equation
end Curvature.Graph.Heights
