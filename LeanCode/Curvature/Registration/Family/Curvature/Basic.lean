import Curvature.Registration.Family.Geometry.Basic

/-!
# The two physical differentials of a registered family

For Lemma 125.14 (`st:fd188-2:caps`), differentiate on the
strip, including the two faces, then include the shifted physical cut
in the original ambient spacetime. The differential is an isometry
on the entire four-dimensional tangent space.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

variable {K v₀ : ℝ} (W : StripWindow K v₀)

theorem StripWindow.push_normal (x : W.Cut) :
    mfderiv A W.I (Subtype.val : W.Cut → W.M) x (normal A W.metric W.clock x) =
      W.r • normal W.I W.g W.t x.val := by
  have he := W.unscaled.normal_scale W.b.val W.scale x
  rw [show normal A W.metric W.clock x = _ from he,map_smul]
  exact congrArg (W.r • ·) (W.chart.normal W.dev.space.slab.metric W.dev.space.slab.clock x)

namespace FamilyGeometry
variable {W} {F : FamilyConstants} {R : UnitSlab true} {ψ : StripCap W R}
    (G : FamilyGeometry W F R ψ) {z : Model}

abbrev cutD (z : Model) : Model →L[ℝ] TangentSpace A (G.Φ z) :=
  mfderivWithin D₄ A G.Φ G.domain z
abbrev physicalD (z : Model) : Model →L[ℝ] TangentSpace W.I (G.Φ z).val :=
  (mfderiv A W.I (Subtype.val : W.Cut → W.M) (G.Φ z)).comp (G.cutD z)

theorem physicalD_eq (hz : z ∈ G.domain) :
    G.physicalD z = mfderivWithin D₄ W.I (Subtype.val ∘ G.Φ) G.domain z :=
  (mfderiv_comp_mfderivWithin z (W.chart.smooth.mdifferentiable (by simp) _)
    ((G.smooth _ hz).mdifferentiableWithinAt (by simp))
    (G.unique _ hz).uniqueMDiffWithinAt).symm

theorem physical_normal (u : Model)
    (hu : G.cutD z u = Curvature.normal A W.metric W.clock (G.Φ z)) :
    G.physicalD z u = W.r • Curvature.normal W.I W.g W.t (G.Φ z).val :=
  (congrArg (mfderiv A W.I (Subtype.val : W.Cut → W.M) (G.Φ z)) hu).trans
    (W.push_normal _)

theorem physical_metric (hz : z ∈ G.domain) (u v : Model) :
    ((W.r^2)⁻¹ • W.g) (G.Φ z).val (G.physicalD z u) (G.physicalD z v) =
      R.coordMetric z u v := G.isometry z hz u v

theorem cutD_invertible (hz : z ∈ G.domain) : (G.cutD z).IsInvertible := by
  have hi : Function.Injective (G.cutD z) := by
    intro u v huv
    apply (R.coord_invertible (G.domain_sub hz)).injective
    apply R.slab.metric.nondegenerate
    ext w
    obtain ⟨x,rfl⟩ := (R.coord_invertible (G.domain_sub hz)).surjective w
    change R.coordMetric z u x = R.coordMetric z v x
    rw [← G.isometry z hz,← G.isometry z hz]
    exact congrArg (fun y => W.metric (G.Φ z) y (G.cutD z x)) huv
  letI := tangent_finite A (G.Φ z)
  have he : finrank ℝ Model = finrank ℝ (TangentSpace A (G.Φ z)) := by
    rw [tangent_finrank]
    exact Einstein.spacetime.toLinearEquiv.finrank_eq
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (G.cutD z).toLinearMap) he).mp hi
  letI : T2Space (TangentSpace A (G.Φ z)) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  exact ⟨(LinearEquiv.ofBijective (G.cutD z).toLinearMap ⟨hi,hu⟩).toContinuousLinearEquiv,rfl⟩

theorem physicalD_invertible (hz : z ∈ G.domain) : (G.physicalD z).IsInvertible :=
  (W.chart.invertible _).comp (G.cutD_invertible hz)

end FamilyGeometry
end Curvature.Registration
