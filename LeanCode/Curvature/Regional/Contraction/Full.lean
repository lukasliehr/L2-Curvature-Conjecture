import Curvature.Regional.Contraction.Fields
import Curvature.Registration.UnitAtoms.Faces

/-!
# Comparing a retained projection with a full phase face

For `st:fm195-2:strip-energy`, use the actual pushforward measure of
the retained family at each level. The generator is prescribed only
on the time interior. The projected derivative vanishes elsewhere.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction

open Registration (UnitSlab UnitPhase UnitSources)
open ScalarRegion (cutDerivative fullDerivative derivativeLength)
open Angular (Sphere)

variable {terminal : Bool} {R : UnitSlab terminal}
    {K : Type*} [Fintype K] {D : Set R.M} {z : K → R.M → ℝ}

def fullFace (ph : UnitPhase R) (D : Set R.M) (z : K → R.M → ℝ) (θ : Sphere) (v : ℝ) :=
  eLpNorm (fun q : ph.face θ v => derivativeLength (fullDerivative R.C z q.val (ph.L θ q.val)))
    2 ((ph.μL θ v).restrict (Subtype.val ⁻¹' D))

variable {n : ℕ} {ph : Fin n → UnitPhase R} {G : UnitSources ph}
    {C₀ : ℝ} {P : Cartan.PhaseFamily R.cartan C₀ G.ν}

theorem retained_face (hr : G.Retains P) (hD : MeasurableSet D)
    (γ : G.Γ) (θ : Sphere) (v : ℝ) :
    ScalarRegion.faceNorm D z P γ θ v ≤ fullFace (G.phase γ) D z θ v := by
  let L (p : R.M) := derivativeLength (fullDerivative R.C z p ((G.phase γ).L θ p))
  have he : ∀ᵐ q ∂P.faceMeasure γ θ v, R.τ q.val ∈ interior (P.cut γ) :=
    ae_iff.mpr (P.face_ends γ θ v)
  have he' : (fun q : P.faceSet γ θ v => derivativeLength (cutDerivative P z γ θ q.val))
      =ᵐ[(P.faceMeasure γ θ v).restrict (Subtype.val ⁻¹' D)] L ∘ Subtype.val := by
    filter_upwards [ae_restrict_of_ae he] with q hq
    rw [(ScalarRegion.cutDerivative_interior P z γ θ q.val hq).1,
      hr.L γ θ q.val (by rwa [← hr.cut_eq])]
    rfl
  have hp := MeasurableEmbedding.subtype_coe (P.face_measurable γ θ v)
  have hu : MeasurableSet {p | (G.phase γ).u θ p = v} :=
    measurableSet_eq_fun
      (Coarea.scalar_contMDiff ((G.phase γ).setting θ).smooth_u).continuous.measurable
      measurable_const
  have hq : MeasurableEmbedding (Subtype.val : (G.phase γ).face θ v → R.M) :=
    MeasurableEmbedding.subtype_coe hu
  rw [ScalarRegion.faceNorm,eLpNorm_congr_ae he',fullFace,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (hD.preimage measurable_subtype_coe),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (hD.preimage measurable_subtype_coe)]
  change eLpNorm ((D.indicator L) ∘ Subtype.val) 2 (P.faceMeasure γ θ v) ≤
    eLpNorm ((D.indicator L) ∘ Subtype.val) 2 ((G.phase γ).μL θ v)
  rw [← hp.eLpNorm_map_measure,hr.face_measure]
  erw [hq.eLpNorm_map_measure]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem retained_projected (hr : G.Retains P) (hD : MeasurableSet D)
    {F : ℝ≥0∞} (hF : ∀ i θ v, fullFace (ph i) D z θ v ≤ F) :
    projectedFlux P D z ≤ F := by
  refine (projected_le P D z).trans (iSup_le fun γ => iSup_le fun θ => iSup_le fun v => ?_)
  exact (retained_face hr hD γ θ v).trans (hF (G.branch γ) θ v)

end Curvature.Regional.Contraction
