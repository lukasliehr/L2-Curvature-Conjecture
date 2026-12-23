import Curvature.Optical.Buffer.Angular.SameSlab
import Curvature.Optical.PhaseSlab.Faces

/-!
# The measures of two slabs with the same metric

For `st:angular:sectors`. A prepared buffer and a signed prefix are given on the same product if
their lapse, slice metrics and phases agree at all times of the closed slab. Then the slice volumes,
the slab volumes, the section areas and the measures of the faces are the same.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open AngularGeometry AngularGeometry.NormalSlab
open Angular (ChartPlane Space Sphere)

variable {J : Time.Domain} {D D' : NormalSlab J Space Space}

namespace SameSlab

variable (h : SameSlab D D')
include h

theorem sliceVolume (t : ℝ) : PhaseSlab.sliceVolume D t = PhaseSlab.sliceVolume D' t := by
  by_cases ht : t ∈ J.carrier
  · have key : ∀ (g g' : Space → Chart.Form Space) (hg : IsRiemannian 𝓘(ℝ,Space) g)
        (hg' : IsRiemannian 𝓘(ℝ,Space) g'),
        g = g' → hg.toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ Space) =
          hg'.toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ Space) := by
      rintro g _ hg hg' rfl
      rfl
    rw [PhaseSlab.sliceVolume,PhaseSlab.sliceVolume,dif_pos ht,dif_pos ht]
    exact key _ _ (D.riemannian t ht) (D'.riemannian t ht) (h.slices t ht)
  · rw [PhaseSlab.sliceVolume,PhaseSlab.sliceVolume,dif_neg ht,dif_neg ht]

theorem flatVolume : PhaseSlab.flatVolume D = PhaseSlab.flatVolume D' := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [PhaseSlab.lintegral_flatVolume D hf,PhaseSlab.lintegral_flatVolume D' hf]
  simp only [h.sliceVolume]

/-- The spacetime volumes `n dt dμ_t` agree. -/
theorem slabVolume : PhaseSlab.slabVolume D = PhaseSlab.slabVolume D' := by
  rw [PhaseSlab.slabVolume,PhaseSlab.slabVolume,← h.flatVolume]
  refine withDensity_congr_ae ?_
  refine Filter.mem_of_superset (compl_mem_ae_iff.mpr (PhaseSlab.flatVolume_compl D)) fun q hq => ?_
  exact congrArg ENNReal.ofReal (h.lapse q (not_not.mp hq).1)

end SameSlab

namespace SamePhase

variable {P : PositivePhase D ChartPlane (univ : Set Sphere)}
    {P' : PositivePhase D' ChartPlane (univ : Set Sphere)} (h : SamePhase P P')
include h

/-- The sections of the same label have the same area. -/
theorem sectionArea (t v : ℝ) (θ : Sphere) :
    PhaseSlab.sectionArea P t v θ = PhaseSlab.sectionArea P' t v θ := by
  by_cases ht : t ∈ J.carrier ∧ θ ∈ (univ : Set Sphere)
  · have key : ∀ (g g' : Space → Chart.Form Space) (f f' : Space → ℝ)
        (hf : Coarea.RegularLevel g univ f) (hf' : Coarea.RegularLevel g' univ f'), g = g' →
          f = f' → (hf.area v).map Subtype.val = (hf'.area v).map Subtype.val := by
      rintro g _ f _ hf hf' rfl rfl
      rfl
    rw [PhaseSlab.sectionArea_eq P ht.1 ht.2,PhaseSlab.sectionArea_eq P' ht.1 ht.2]
    exact key _ _ _ _ _ _ (h.slab.slices t ht.1) (funext fun x => h.phase t ht.1 x θ)
  · rw [PhaseSlab.sectionArea_outside P ht,PhaseSlab.sectionArea_outside P' ht]

/-- The measures `dt dA_t` on the faces of the same label agree. -/
theorem face (v : ℝ) (θ : Sphere) : PhaseSlab.face P v θ = PhaseSlab.face P' v θ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [PhaseSlab.lintegral_face P hf,PhaseSlab.lintegral_face P' hf]
  simp only [h.sectionArea]

end SamePhase
end Curvature.Optical.Buffer
