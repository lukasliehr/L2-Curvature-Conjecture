import Curvature.WaveAtlas.Product.Initial
import Curvature.WaveAtlas.Images.Transport

/-!
# Intrinsic vacuum and harmonic clock on the product

The time coordinate in every wave chart is the product clock.
Restricting to the normal image keeps each point in the vacuum
part of its original patch, including the end chart.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.PatchFamily

open Harmonic (X)
open Einstein (point spacetime spacePart)
open NormalFoliation (Data)
open Sobolev (axis)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    {Q : PatchFamily P C T J} {ha : 0 < a} {α : A}

theorem chart_vacuum_domain (Q : PatchFamily P C T J) (ha : 0 < a)
    (hT : 2*a < T) (hc : Flow.c Λ*T ≤ r/32) (α : A) (i : L.Patches)
    {p : OpenSlab a Y} (hp : p.2 ∈ L.U i) :
    Q.chart a ha α i p ∈ Einstein.NormalFlow.slab (2*T) (Domains.Ω r R i) := by
  have H := Q.chart_stays ha hT hc α i hp
  exact ⟨Ioo_subset_Ioo (by linarith [Q.time.1] : -(2*T) ≤ -T)
    (by linarith [Q.time.1]) H.1,H.2⟩

namespace Representation
variable {G : BilinearField A₄ (OpenSlab a Y)} (h : Q.Representation a ha α G)
    (hT : 2*a < T) (hc : Flow.c Λ*T ≤ r/32)
include h hT hc

theorem equations (p : OpenSlab a Y) :
    h.lorentz.toSmoothMetric.ricciJet 0 p = 0 ∧ h.lorentz.toSmoothMetric.wave clock p = 0 := by
  obtain ⟨i,hi⟩ := L.U_cover p.2
  have hp := (Q.domain_label ha hT α i p).mpr hi
  have hd : finrank ℝ (ℝ × X) = 4 := by rw [finrank_prod,finrank_self]; simp [Harmonic.X]
  have hm := Q.chart_vacuum_domain ha hT hc α i hi
  have hi' := fun p hp => h.pull i p ((Q.domain_label ha hT α i p).mp hp)
  have he := Q.chart_smooth ha α i
  have hu := (Q.patch α i).form_setting.regular
  have hv := Q.chart_maps ha hT α i
  have ho := (Q.chart a ha α i).open_source
  have hO := Einstein.Iteration.isOpen_openSlab (2*T)
  have hs := (Q.patch α i).smooth
  refine ⟨chart_vacuum h.lorentz.toSmoothMetric ho he hd hO hs hu hv hi' hp
      ((Q.patch α i).vacuum _ hm),?_⟩
  exact (chart_wave h.lorentz.toSmoothMetric ho he hd hO hs hu hv hi' hp 0).trans
    ((Q.patch α i).wave _ hm 0)

end Representation
end Curvature.WaveAtlas.PatchFamily
