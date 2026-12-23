import Curvature.Aggregation.PrefixData.Domain
import Curvature.Strategy.PrefixAlignment.Background
import Curvature.Strategy.PrefixWaves.BandInputs

/-!
# The common isometry of aligned inputs

For `st:zp-s147:prepared-prefix`. The alignment of the phase `v_- = -u_-` in
`st:a28-optical-prefix:main` is stated on the closed product with its two time faces. There the
isometry has values in the vectors which are tangent to the slices. In the labels `(t,x)` it is one
linear isometry of the Euclidean space onto the tangent space of the slice, common to all angles,
and the errors of the values and of the round derivatives of `N = b∇(-u_-)` have the sum at most
`1/2400`. This is the second optical condition of `D₀`.
-/

open Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PrefixVerification

open Angular (Space Sphere planeAt)
open Coarea (vectorLength)
open Dispersive (Aligned angularD angularLength le_angularLength angularLength_nonneg)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Alignment (Background alignmentError eq_spatialVector spatialVector)
open Optical.Buffer (mapNorm mapNorm_le)
open Optical.NormalData (Event Sign minus)
open Optical.NormalizedPhase.Interval
open PrefixData (CommonIsometry)
open Strategy.PrefixWaves (AlignedPhases)
open Strategy.Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

/-- On an aligned background the isometry at a point of the closed product is one linear isometry
onto the tangent space of the slice. -/
theorem background_isometry {Λ S δ : ℝ} (B : Background Λ S) (σ : Sign)
    (H : Aligned (B.family σ) (Icc 0 S) δ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
    ∃ Q : Space →L[ℝ] Space, (∀ v w, B.datum.slab.slice (t,x) (Q v) (Q w) = ⟪v,w⟫) ∧
      ∀ θ : Sphere, alignmentError (B.sliceMetric t) x (B.datum.V σ (t,x)) Q θ ≤ δ := by
  let q : B.toFramed.times × Space := (⟨t,ht⟩,x)
  obtain ⟨Q,h₁,h₂,h₃⟩ := H.isometry q ht
  let R : Space →L[ℝ] Space := (ContinuousLinearMap.snd ℝ ℝ Space).comp
    ((dι q : TangentSpace A₀ q →L[ℝ] Event).comp Q)
  have hR : Q = (spatialVector q).comp R := by
    refine ContinuousLinearMap.ext fun v => eq_spatialVector (Prod.ext ?_ rfl)
    exact (ProductSlab.clock_deriv q (Q v)).symm.trans (h₁ v)
  rw [hR] at h₂ h₃
  exact ⟨R,fun v w => (B.field_spatial q (R v) (R w)).symm.trans (h₂ v w),
    fun θ => (B.family_error σ q θ R).symm.trans_le (h₃ θ)⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d Λ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- **The second optical condition of `D₀`.** Inputs whose phases are aligned at `1/2400` have at
every point of the closed slab one linear isometry for all angles and the normals of `v_- = -u_-`,
in the slice metric and with the round norm in the domain. -/
theorem commonIsometry {I : Inputs P D hs S d z} (hc : Compared I.toFramed Λ)
    (H : AlignedPhases I) : CommonIsometry I.transported (1/2400) := by
  intro t ht x
  let B := I.alignmentBackground hc
  obtain ⟨Q,h₁,h₂⟩ := background_isometry B minus
    (H minus (Icc 0 S) Subset.rfl ordConnected_Icc).2 ht x
  refine ⟨Q,h₁,fun θ => le_trans (add_le_add le_rfl ?_) (h₂ θ)⟩
  exact mapNorm_le _ _ _ (angularLength_nonneg _) fun v =>
    le_angularLength (I := 𝓘(ℝ,Space)) (g := B.sliceMetric t) (p := x) _ v

end Curvature.Aggregation.PrefixVerification
