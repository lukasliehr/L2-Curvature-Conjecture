import Curvature.Optical.MassiveShear.AngularGradient.Continuity
import Curvature.Optical.MassiveShear.AngularGradient.Pairs
import Curvature.Optical.MassiveShear.AngularGradient.TimeNorms

/-!
# The norms of the residual and of its angular derivative on a face

For `st:fd116-2:angular-gradient`. The sizes of `Y` and `D_ωY` are at most the norms of the pairs
`R` and `W`. These solve the block equation on every cut with sources whose entries have common
bounds. So the norms on the face follow from the bound of the comparison function on the slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open Sharp (X slab)

/-- The size of the tensor is at most the norm of the pair. -/
theorem Sheet.size_le_skewPair {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ)
    (y : X) {U : (ℝ × Space) [×2]→L[ℝ] ℝ} {V : (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hs : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU : (G.phase.jet (C.Φ y) θ).stf U = U) :
    G.phase.size (C.Φ y) θ U ≤ ‖C.skewPair U V y‖ := by
  rw [C.skewPair_norm y]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [C.pair_norm_sq y hs hU]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The constant of the angular gradient in terms of the bound of the comparison function. -/
def gradientCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) (E : ℝ) : ℝ :=
  faceCost T |√2| |sourceCost K| E +
    faceCost T |(|√2| * secondWeight K)| |imageCost T prof| E

theorem gradientCost_pos {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) (E : ℝ) :
    0 < gradientCost T prof E := add_pos (faceCost_pos T _ _ E) (faceCost_pos T _ _ E)

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
include H

theorem Split.residual_le (t : Time S) (y : X) :
    ‖D.mag θ (fun p => D.residual U p θ) ((D.face v θ).Φ (t.val,y))‖ ≤
      ‖D.residualPair U Z v θ t y‖ := by
  have h₁ := (H.residual_field t).screen ((D.sheet v θ t).Φ y) t.property θ (mem_univ θ)
  have h₂ := H.residual_stf θ t ((D.sheet v θ t).κ y)
  have e : D.residual (D.at U t) ((D.sheet v θ t).Φ y) = D.residual U ((D.sheet v θ t).Φ y) :=
    H.residual_value t ((D.sheet v θ t).κ y)
  rw [H.residual_value t ((D.sheet v θ t).κ y)] at h₂
  rw [e] at h₁
  rw [Real.norm_of_nonneg (show 0 ≤ D.mag θ (fun p => D.residual U p θ)
    ((D.face v θ).Φ (t.val,y)) from D.phase.size_nonneg _)]
  exact (D.sheet v θ t).size_le_skewPair y h₁ h₂

theorem Split.residualD_le (ϑ : planeAt θ) (t : Time S) (y : X) :
    ‖D.mag θ (D.residualD U ϑ) ((D.face v θ).Φ (t.val,y))‖ ≤
      ‖D.residualAngular U Z v θ t (direction θ ϑ) y‖ := by
  have h₁ := H.angularEquations.screen (p := (D.sheet v θ t).Φ y) t.property θ (direction θ ϑ)
  have h₂ := H.residual_angular_stf θ t (direction θ ϑ) ((D.sheet v θ t).κ y)
  rw [H.residual_value t ((D.sheet v θ t).κ y)] at h₂
  rw [Real.norm_of_nonneg (show 0 ≤ D.mag θ (D.residualD U ϑ)
    ((D.face v θ).Φ (t.val,y)) from D.phase.size_nonneg _)]
  exact (D.sheet v θ t).size_le_skewPair y h₁ h₂

/-- The norms on a face of the residual and its angular derivative in terms of the comparison
function. -/
theorem Split.gradient_norms {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1) {E : ℝ} (hE : 0 ≤ E)
    (he : eLpNorm (D.envelope ϑ ∘ (D.face v θ).Φ) 2 (slab S) ≤ ENNReal.ofReal (E*η))
    (hd : ∀ t, D.InDomain v θ t (D.residualPair U Z v θ t)) :
    (D.face v θ).bulk 2 (D.mag θ fun p => D.residual U p θ) +
        (D.face v θ).bulk 6 (D.mag θ fun p => D.residual U p θ) ≤
          ENNReal.ofReal (faceCost T |√2| |sourceCost K| E * η) ∧
      (D.face v θ).bulk 2 (D.mag θ (D.residualD U ϑ)) +
        (D.face v θ).bulk 6 (D.mag θ (D.residualD U ϑ)) ≤
          ENNReal.ofReal (faceCost T |(|√2| * secondWeight K)| |imageCost T prof| E * η) := by
  have hη := D.size.1
  have hf := (D.face v θ).envelope_continuousOn ϑ
  obtain ⟨h₁,h₂⟩ := H.residual_continuousOn v θ ϑ
  exact ⟨D.face_norms (abs_nonneg _) (abs_nonneg _) hE hf he h₁ hd
    (H.residualPair_equation v θ) (fun t k => (D.source_entries v θ t ϑ k).mono le_rfl
      (mul_le_mul_of_nonneg_right (le_abs_self _) hη))
    (fun t y => (D.sheet v θ t).rotatedPair_columns y _ _) (H.residual_le v θ),
    D.face_norms (abs_nonneg _) (abs_nonneg _) hE hf he h₂
      (fun t => H.residualAngular_domain v θ t (direction θ ϑ))
      (fun t => H.residualAngular_equation v θ t (direction θ ϑ))
      (fun t k => (H.image_entries v θ t hϑ k).mono (le_abs_self _)
        (mul_le_mul_of_nonneg_right (le_abs_self _) hη))
      (fun t y => (D.sheet v θ t).rotatedPair_columns y _ _) (H.residualD_le v θ ϑ)⟩

end Prepared

end Curvature.Optical.MassiveShear
