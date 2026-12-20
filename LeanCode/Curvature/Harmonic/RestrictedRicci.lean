import Curvature.Harmonic.RestrictedVolume
import Curvature.Measure.ChartDensity.Induced

/-!
# Restriction of Ricci and its geometric norm

In `st:x3-019:component` apply the intrinsic isometry formula to the
open embedding. Push the restricted volume through the same inclusion.
This also gives the L² identity for infinite integrals.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

theorem restricted_ricciJet (p : U) (j : ℕ) :
    (restrict_riemannian hg U).ricciJet j p = hg.ricciJet j p.val := by
  have hc : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hi (z : U) (u v : TangentSpace I z) : restrictMetric U g z u v =
      g z.val (mfderiv I I (Subtype.val : U → M) z u)
        (mfderiv I I (Subtype.val : U → M) z v) := by
    rw [inclusion_derivative]
    rfl
  ext w
  have he := (restrict_riemannian hg U).ricciJet_map hg.toSmoothMetric
    (hc.mdifferentiable (by simp)) (chartExtensions_of_smooth hc) rfl hi j p w
  rw [inclusion_derivative] at he
  exact he


theorem restricted_ricci (p : U) :
    ricci (restrict_riemannian hg U) p = ricci hg p.val := by
  unfold ricci
  rw [restricted_ricciJet hg U p 0]
  rfl

theorem restricted_ricci_norm (p : U) :
    (restrict_riemannian hg U).tensorNorm (ricci (restrict_riemannian hg U) p) =
      hg.tensorNorm (ricci hg p.val) := by
  rw [restricted_ricci hg U]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem volume_pushforward (A : Set U) :
    ((volumeMeasure (restrict_riemannian hg U)).restrict A).map (Subtype.val : U → M) =
      (volumeMeasure hg).restrict (Subtype.val '' A) := by
  have hm : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  ext S hS
  rw [Measure.map_apply hm.measurable hS, Measure.restrict_apply (hm.measurable hS),
    volume_image hg U, Measure.restrict_apply hS, image_preimage_inter]

theorem ricciSize_image (A : Set U) :
    ricciSize (restrict_riemannian hg U) A = ricciSize hg (Subtype.val '' A) := by
  have hm : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  rw [ricciSize,ricciSize,← volume_pushforward hg U,hm.eLpNorm_map_measure]
  exact eLpNorm_congr_ae (.of_forall fun p => restricted_ricci_norm hg U p)

end Curvature.Harmonic
