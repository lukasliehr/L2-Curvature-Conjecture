import Curvature.Reduction.SmallData
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Introduction.Development.ComparisonLeaf

/-!
# Small data under isometries

For the restriction statement of `st:strategyoftheproof:setting`. A diffeomorphism that
carries the metric and the second form of one datum to those of another preserves the end
decay, the three initial sizes and the unit volume radius.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Reduction.SmallData

open Harmonic (X)
open Weighted (exterior vol)

local notation "I" => 𝓘(ℝ,X)

universe u v
variable {D : MaximalData.{u}} {D' : MaximalData.{v}} (Φ : Diffeomorph I I D.M D'.M ∞)
    (hg : inducedField I I Φ D'.g = D.g) (hk : inducedField I I Φ D'.k = D.k)

include hg hk

theorem decay (h : D'.AsymptoticallyFlat) : D.AsymptoticallyFlat := by
  obtain ⟨c,hd,hd'⟩ := h
  have he : ∀ᵐ x ∂vol (exterior 1), x ∈ exterior 1 :=
    ae_restrict_mem (exterior 1).isOpen.measurableSet
  refine ⟨c.pull Φ,(D.decays_congr _ ?_ ?_).mpr ⟨hd,hd'⟩⟩
  · exact he.mono fun _ hx => c.pull_metricArray Φ hg hx
  · exact he.mono fun _ hx => c.pull_array Φ hk hx

/-- Smallness depends only on the isometry class of the datum. -/
theorem of_isometry {ε : ℝ} (h : SmallData D' ε) : SmallData D ε := by
  obtain ⟨ha,h₀,h₁,hr,hs,hv⟩ := iff_borel.mp h
  have eR : R D = IsometricPullback.pull Φ (R D') :=
    IsometricPullback.curvature Φ D.metric D'.metric hg 0
  have eK : K D = IsometricPullback.pull Φ (K D') := IsometricPullback.form Φ hk
  have eN : nablaK D = IsometricPullback.pull Φ (nablaK D') := by
    rw [nablaK,eK]
    exact IsometricPullback.covariantDerivative Φ D.metric D'.metric hg Initial.basis D'.k_regular
  refine iff_borel.mpr ⟨decay Φ hg hk ha,h₀,h₁,?_,?_,?_⟩
  · rwa [eR,IsometricPullback.tensorL2 Φ D.metric D'.metric hg]
  · rwa [eN,eK,IsometricPullback.tensorL2 Φ D.metric D'.metric hg,
      IsometricPullback.tensorL2 Φ D.metric D'.metric hg]
  · have hv' : ENNReal.ofReal (1/2) ≤ volumeRadius D'.metric 1 := (radius_iff D').mpr hv
    refine (radius_iff D).mp ?_
    rwa [IsometricPullback.volumeRadius_eq Φ D.metric D'.metric hg]

end Curvature.Reduction.SmallData
