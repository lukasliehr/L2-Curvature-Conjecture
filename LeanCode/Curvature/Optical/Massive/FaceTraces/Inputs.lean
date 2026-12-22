import Curvature.Optical.Massive.FaceTraces.Inputs.Block
import Curvature.Optical.Massive.FaceTraces.Inputs.Read
import Curvature.Optical.Massive.Correction.Bilinear.Read
import Curvature.Optical.Hodge.Setting.Coordinates

/-!
# Actual energy inputs to the corrected face inverse

For `st:fd110-1:face-traces`, the constants for the two transported
covectors depend only on the comparison constant and fixed profiles.
Their Sobolev representatives give the classical frame entries on
every slice, including the endpoints.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Inputs

open Sharp (X time slab Cutoff)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth)
open Sharp.Euclidean (energy)
open Planar (Base strip)
open Heat.Parameter (Time)
open EnergySpace (smoothCost smoothCost_pos)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Face C₀ h η s E M) (hc : h + η ≤ (2*C₀)⁻¹)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Correction.Bilinear (read_list)

def faceCost (C₀ : ℝ) := cost * covectorCost C₀ Correction.Bilinear.read

theorem faceCost_one (h₀ : 1 ≤ C₀) : 1 ≤ faceCost C₀ :=
  one_le_mul_of_one_le_of_one_le cost_one (covectorCost_one h₀ _)

include hc in
theorem field (χ : Cutoff) {F : SlabField 0 1} (hf : Smooth s F)
    (he : D.energy (D.list F) ≤ ENNReal.ofReal (C₀*η)) :
    ∃ Z : CovectorData s (faceCost C₀ * η), ∀ t,
      ⇑(value (Z.z t)) =ᵐ[volume] fun x =>
        (WithLp.toLp 2 fun i => CutTrace.first D.toSetting F i (t,x) : X) := by
  obtain ⟨Z,hZ⟩ := read_field D hc χ Correction.Bilinear.read hf he
  refine ⟨Z,fun t => (hZ t).trans (.of_forall fun x => ?_)⟩
  exact PiLp.ext (fun i => read_list D.toSetting F (t,x) i)

include hc in
theorem fields (χ : Cutoff) :
    ∃ z k : CovectorData s (faceCost C₀ * η),
      (∀ t, ⇑(value (z.z t)) =ᵐ[volume] fun x =>
        (WithLp.toLp 2 fun i => CutTrace.first D.toSetting D.zeta i (t,x) : X)) ∧
      (∀ t, ⇑(value (k.z t)) =ᵐ[volume] fun x =>
        (WithLp.toLp 2 fun i => CutTrace.first D.toSetting D.kappaBar i (t,x) : X)) := by
  obtain ⟨z,hz⟩ := field D hc χ D.zeta_smooth (zeta_size D)
  obtain ⟨k,hk⟩ := field D hc χ D.kappaBar_smooth (kappa_size D)
  exact ⟨z,k,hz,hk⟩

theorem face (χ : Cutoff) (h₀ : 1 ≤ C₀) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {s h η : ℝ} (D : Face C₀ h η s E M), h + η ≤ (2*C₀)⁻¹ →
      ∃ z k : CovectorData s (b * η),
        (∀ t, ⇑(value (z.z t)) =ᵐ[volume] fun x =>
          (WithLp.toLp 2 fun i => CutTrace.first D.toSetting D.zeta i (t,x) : X)) ∧
        (∀ t, ⇑(value (k.z t)) =ᵐ[volume] fun x =>
          (WithLp.toLp 2 fun i => CutTrace.first D.toSetting D.kappaBar i (t,x) : X)) :=
  ⟨faceCost C₀,faceCost_one h₀,fun D hs => fields D hs χ⟩

end Curvature.Optical.Massive.FaceTraces.Inputs
