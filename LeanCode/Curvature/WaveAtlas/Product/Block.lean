import Curvature.WaveAtlas.Product.Glue

/-!
# Sign and block structure of the glued field

The block calculation is taken directly from the differential of
the normal flow. Smoothness is verified separately in the preferred
charts of the product.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.PatchFamily

open Harmonic (X)
open Einstein (point spacetime spacePart)
open NormalFoliation (time)
open NormalFoliation.Data (timeField)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    {Q : PatchFamily P C T J} {ha : 0 < a} {α : A}
    {G : BilinearField A₄ (OpenSlab a Y)}

namespace Agrees
variable (h : Q.Agrees ha α G) (hT : 2*a < T)
include h hT

theorem metric : SmoothMetric A₄ G := by
  constructor
  · intro p u v
    obtain ⟨i,hi⟩ := L.U_cover p.2
    have hm := (Q.domain_label ha hT α i p).mpr hi
    rw [h i p hi]
    exact (Q.patch α i).form_setting.metric_on.symm _ (Q.chart_maps ha hT α i hm) _ _
  · intro p u v hev
    obtain ⟨i,hi⟩ := L.U_cover p.2
    have hm := (Q.domain_label ha hT α i p).mpr hi
    have hb := Q.chart_bijective ha α i hm
    have hn := (Q.patch α i).form_setting.metric_on.invertible _ (Q.chart_maps ha hT α i hm)
    rw [h i p hi] at hev
    apply hb.1
    apply hn.injective
    ext1 w
    obtain ⟨w,rfl⟩ := hb.2 w
    exact DFunLike.congr_fun hev w
  · intro p q hq
    obtain ⟨i,hi⟩ := L.U_cover p.2
    have hm := (Q.domain_label ha hT α i p).mpr hi
    exact GlueCharts.metric_entries (Q.chart a ha α i).open_source hm hq
      (fun z hz => h i z ((Q.domain_label ha hT α i z).mp hz))
      (Q.proposal_entries ha hT α i p hm q hq)

theorem local_block (i : L.Patches) (p : OpenSlab a Y) (hp : p.2 ∈ L.U i)
    (u v : TangentSpace A₄ p) :
    let D := Atlas.differential (L.θ_atlas i) hp.1
    G p u v = -(Einstein.NormalFlow.lapse (Q.G α i) (Q.chart a ha α i p))^2 *
        (u : ℝ × X).1 * (v : ℝ × X).1 +
      Einstein.NormalFlow.sliceMetric T univ (Q.G α i) (p.1.val,L.θ i p.2)
        (D (u : ℝ × X).2) (D (v : ℝ × X).2) := by
  rw [h i p hp]
  exact Q.chart_block ha hT α i p hp u v

theorem time_eq (i : L.Patches) (p : OpenSlab a Y) (hp : p.2 ∈ L.U i) :
    G p (timeField X p) (timeField X p) =
      -(Einstein.NormalFlow.lapse (Q.G α i) (Q.chart a ha α i p))^2 := by
  rw [h.local_block hT i p hp]
  simp [timeField,NormalFoliation.time]
  let D := Atlas.differential (L.θ_atlas i) hp.1
  have he : D (0:X) = 0 := map_zero D
  rw [he,map_zero]

theorem split : Split G := by
  refine ⟨h.metric hT,?_,?_,?_⟩
  · intro p
    obtain ⟨i,hi⟩ := L.U_cover p.2
    have hm := (Q.domain_label ha hT α i p).mpr hi
    rw [h.time_eq hT i p hi]
    exact neg_neg_of_pos (sq_pos_of_pos
      ((Q.patch α i).form_setting.lapse_pos (Q.chart_maps ha hT α i hm)))
  · intro p v hv
    obtain ⟨i,hi⟩ := L.U_cover p.2
    rw [h.local_block hT i p hi]
    simp only [mul_zero,zero_add]
    exact (Q.patch α i).flow_setting.slice_positive
      ((Q.patch α i).flow_mem (mem_time hT p.1) (L.θ i p.2)) _
      ((map_ne_zero_iff _ (Atlas.differential (L.θ_atlas i) hi.1).injective).mpr hv)
  · intro p u v
    obtain ⟨i,hi⟩ := L.U_cover p.2
    rw [h.time_eq hT i p hi,h.local_block hT i p hi,h.local_block hT i p hi]
    simp

end Agrees
end Curvature.WaveAtlas.PatchFamily
