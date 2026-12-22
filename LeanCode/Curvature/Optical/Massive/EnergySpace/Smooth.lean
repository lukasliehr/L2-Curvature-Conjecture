import Curvature.Optical.Massive.EnergySpace.Smooth.Domain
import Curvature.Optical.Massive.EnergySpace.Smooth.Bound
import Curvature.Optical.Bootstrap.Energy

/-!
# Scalarization in a matching smooth planar chart

The leaf and bulk comparisons of `st:fm110-2:energy-space`
can also be applied when the planar hypotheses are available.
Neither a smallness assumption nor finite cap size is required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab RealEnergy)
open Sharp.Frame (Leaf Slab ListSpace Word SlabField spatialField frameFactor)
open Sharp.Euclidean (InEnergy energy realSize)
open Sobolev (L2Class Hs Gradient axis)

variable {s K : ℝ} (P : Planar.Geometry K s) {p q : ℕ} {F : SlabField p q}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Smooth

theorem cap_bounds (d : P.Bulk F) :
    realSize (1/2) (d.value 0) ≤ ENNReal.ofReal (frameFactor K (p+q) (1/2)) * d.traceSize ∧
    d.traceSize ≤ ENNReal.ofReal (frameFactor K (p+q) (1/2)) * realSize (1/2) (d.value 0) := by
  let L := P.initialLeaf
  have hh := L.fractional_read (p+q) Sharp.PlaneSobolev.half_range ((L.read (p+q)).symm (d.value 0))
  rw [ContinuousLinearEquiv.apply_symm_apply] at hh
  exact ⟨hh,L.fractional_unread _ Sharp.PlaneSobolev.half_range _⟩

theorem comparison (hρ : P.Density) (hf : Sharp.Frame.Smooth s F) (d : P.Bulk F)
    {u : RealEnergy s (ListSpace (p+q))} (he : u.v =ᵐ[slab s] P.entries F) :
    u.size ≤ ENNReal.ofReal (smoothCost K (p+q)) * d.size ∧
    d.size ≤ ENNReal.ofReal (smoothCost K (p+q)) * u.size := by
  obtain ⟨ht,hc⟩ := time_eq P d he
  obtain ⟨h₁,h₂⟩ := bulk_transfer (correction P (p+q)) (finite_rows P hρ hf d) (weak P hf) he
  obtain ⟨h₃,h₄⟩ := row_size P hρ hf
  have hd : P.two d.dx = P.two (spatialField (P.toSlab hρ) F) := P.two_congr (d.classical hf).2
  rw [Sharp.RealEnergy.size,Planar.Geometry.Bulk.size,ht,hc,eLpNorm_congr_ae he,hd,P.two_eq F]
  exact bounds h₁ h₂ h₃ h₄ (cap_bounds P d).1 (cap_bounds P d).2

theorem planar (hρ : P.Density) (hf : Sharp.Frame.Smooth s F) :
    energy s (P.entries F) ≤ ENNReal.ofReal (smoothCost K (p+q)) * P.energy F ∧
    P.energy F ≤ ENNReal.ofReal (smoothCost K (p+q)) * energy s (P.entries F) := by
  by_cases hn : Nonempty (P.Bulk F)
  · obtain ⟨d⟩ := hn
    obtain ⟨u,hu⟩ := to_flat P hρ hf d
    rw [Sharp.Euclidean.energy_of_ae hu,P.energy_of_bulk d]
    exact comparison P hρ hf d hu.symm
  rw [P.energy_outside hn,Sharp.Euclidean.energy_outside (mt (domain P hρ hf).mpr hn),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (smoothCost_pos K (p+q))).ne']
  exact ⟨le_rfl,le_rfl⟩

end Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem smooth (H : Hodge.Setting s E M) (P : Planar.Geometry K s)
    (hγ : ∀ z ∈ Planar.strip s, (P.P z.1).g z.2 = H.γ z)
    (hc : ∀ z ∈ Planar.strip s, P.B z = H.A z)
    (he : ∀ z ∈ Planar.strip s, P.e z.1 z.2 = H.e z.1 z.2)
    (hP : P.Coordinates) (hf : Sharp.Frame.Smooth s F) :
    energy s (H.list F) ≤ ENNReal.ofReal (smoothCost K (p+q)) * H.energy (H.list F) ∧
    H.energy (H.list F) ≤ ENNReal.ofReal (smoothCost K (p+q)) * energy s (H.list F) := by
  rw [Bootstrap.energy_eq H P hγ hc he hP hf,← Sharp.Euclidean.energy_congr
    (Bootstrap.Energy.entries H P he F)]
  exact Smooth.planar P hP.density hf

end Curvature.Optical.Massive.EnergySpace
