import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The angular sphere with Euclidean surface measure

The sphere has its Borel structure. Its measure is the one induced by
Euclidean volume, with no division by the total mass.
-/

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Pointwise

noncomputable section

namespace Curvature.Angular

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1
abbrev σ : Measure Sphere := (volume : Measure Space).toSphere

def xSpace (z w : Space) : ℝ := (1 + ⟪z, w⟫) / 2

def x (z w : Sphere) : ℝ := xSpace z w

def rotate (Q : Space ≃ₗᵢ[ℝ] Space) (z : Sphere) : Sphere :=
  ⟨Q z, by simp⟩

@[simp] theorem coe_rotate (Q : Space ≃ₗᵢ[ℝ] Space) (z : Sphere) :
    (rotate Q z : Space) = Q z := rfl

theorem continuous_rotate (Q : Space ≃ₗᵢ[ℝ] Space) : Continuous (rotate Q) :=
  (Q.continuous.comp continuous_subtype_val).subtype_mk _

/-- Definition 80.57 (`st:p1-sphere:forms`), cone convention for the surface measure. -/
theorem sphere_cone {s : Set Sphere} (hs : MeasurableSet s) :
    σ s = 3 * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  simpa [Space] using (volume : Measure Space).toSphere_apply' hs

/-- Lemma 80.58 (`st:angular:area`), total mass. -/
theorem sphere_mass : σ.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [Space, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem sphere_mass_ennreal : σ univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [← sphere_mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem cone_preimage (Q : Space ≃ₗᵢ[ℝ] Space) (s : Set Sphere) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (rotate Q ⁻¹' s)) =
      Q ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext u
  constructor
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, Q z, ⟨rotate Q z, hz, rfl⟩, (map_smul Q r (z : Space)).symm⟩
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, heq⟩
    have hz' : rotate Q (rotate Q.symm z) = z := Subtype.ext (Q.apply_symm_apply z)
    refine ⟨r, hr, Q.symm z, ⟨rotate Q.symm z, ?_, rfl⟩, Q.injective ?_⟩
    · exact show rotate Q (rotate Q.symm z) ∈ s from hz'.symm ▸ hz
    · rw [map_smul, Q.apply_symm_apply]
      exact heq

/-- Lemma 80.58 (`st:angular:area`), including orientation-reversing isometries. -/
theorem measurePreserving_rotate (Q : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (rotate Q) σ σ := by
  have hm := (continuous_rotate Q).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, sphere_cone (hm hs), sphere_cone hs, cone_preimage]
  exact congrArg (3 * ·) (Q.measurePreserving.measure_preimage_emb
    Q.toHomeomorph.measurableEmbedding _)

theorem x_comm (z w : Sphere) : x z w = x w z := by
  unfold x xSpace
  rw [real_inner_comm]

theorem x_mem (z w : Sphere) : x z w ∈ Icc (0 : ℝ) 1 := by
  have h : |⟪(z : Space), (w : Space)⟫| ≤ 1 := by
    simpa using abs_real_inner_le_norm (z : Space) (w : Space)
  rw [abs_le] at h
  unfold x xSpace
  constructor <;> linarith

theorem one_sub_x (z w : Sphere) : 1 - x z w = ‖(z : Space) - (w : Space)‖ ^ 2 / 4 := by
  rw [norm_sub_sq_real]
  simp only [x, xSpace, norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere w]
  ring

end Curvature.Angular
