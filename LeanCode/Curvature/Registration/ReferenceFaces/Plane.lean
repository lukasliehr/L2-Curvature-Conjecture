import Curvature.Registration.ReferenceFaces.Inverse
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Smooth global coordinates with planar levels

Rotate the spatial phase chart without changing its time coordinate.
The sheet atlas and time sections are those used in the full optical
measure. The normal is null and nonzero on the entire hypersurface.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

open Sobolev (axis)

open Classical in
def rotate (θ : Sphere) : X ≃ₗᵢ[ℝ] X :=
  if (θ : X) = axis 0 then LinearIsometryEquiv.refl ℝ X
  else (ℝ ∙ ((θ : X) - axis 0))ᗮ.reflection.trans (ℝ ∙ (axis 1 : X))ᗮ.reflection

theorem rotate_angle (θ : Sphere) : rotate θ (θ : X) = axis 0 := by
  rw [rotate]
  split
  · assumption
  rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub
    (show ‖(θ : X)‖ = ‖(axis 0 : X)‖ by simp [norm_eq_of_mem_sphere θ])]
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [axis,EuclideanSpace.inner_single_left]

theorem rotate_det (θ : Sphere) : LinearMap.det (rotate θ).toLinearMap = 1 := by
  rw [rotate]
  split
  · exact LinearMap.det_id
  next h =>
    have hn : (axis 1 : X) ≠ 0 := by simp [axis]
    change LinearMap.det (((ℝ ∙ (axis 1 : X))ᗮ.reflection.toLinearMap).comp
      (ℝ ∙ ((θ : X) - axis 0))ᗮ.reflection.toLinearMap) = _
    rw [LinearMap.det_comp,Submodule.det_reflection,Submodule.det_reflection,
      Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal,
      finrank_span_singleton hn,finrank_span_singleton (sub_ne_zero.mpr h)]
    norm_num

theorem rotate_zero (θ : Sphere) (x : X) : rotate θ x 0 = ⟪(θ : X),x⟫ := by
  rw [← (rotate θ).inner_map_map (θ : X) x,rotate_angle]
  simp [Sobolev.axis,EuclideanSpace.inner_single_left]

variable {terminal : Bool} {R : UnitSlab terminal}
    (P : UnitPhase R) (θ : Sphere)

def rotated : R.M ≃ R.J × X :=
  (P.coordinates θ).trans (Equiv.prodCongr (Equiv.refl _) (rotate θ).toEquiv)

theorem rotated_apply (p : R.M) :
    (P.rotated θ p).1.val = R.τ p ∧ (P.rotated θ p).2 0 = P.u θ p :=
  ⟨rfl,(rotate_zero θ _).trans (P.spatial_pair θ p)⟩

theorem plane (v : ℝ) :
    (P.rotated θ) '' {p | P.u θ p = v} = {z | z.2 0 = v} := by
  ext z
  rw [Equiv.image_eq_preimage_symm,mem_preimage,mem_setOf,mem_setOf,
    ← (P.rotated_apply θ _).2,Equiv.apply_symm_apply]

theorem normal_null (p : R.M) :
    R.g p (gradient A R.g (P.u θ) p) (gradient A R.g (P.u θ) p) = 0 := by
  rw [P.gradient_eq,map_smul (R.g p),smul_apply,map_smul,P.null,smul_zero,smul_zero]

theorem sheet (v : ℝ) :
    letI := ((P.setting θ).atlas v).charted
    IsManifold (𝓡∂ 3) ∞ (P.face θ v) ∧
    ContMDiff (𝓡∂ 3) A ∞ (Subtype.val : P.face θ v → R.M) ∧
    ∀ p : P.face θ v, (𝓡∂ 3).IsBoundaryPoint p ↔ (A).IsBoundaryPoint p.val :=
  ⟨((P.setting θ).atlas v).manifold,((P.setting θ).atlas v).inclusion,
    (P.setting θ).sheet_boundary v⟩

theorem sheet_tangent (v : ℝ) (p : P.face θ v) :
    letI := ((P.setting θ).atlas v).charted
    LinearMap.range (mfderiv (𝓡∂ 3) A (Subtype.val : P.face θ v → R.M) p).toLinearMap =
      LinearMap.ker (mvfderiv A (P.u θ) p.val).toLinearMap ∧
      Function.Surjective (fun z : TangentSpace A p.val =>
        (mvfderiv A R.τ p.val z,mvfderiv A (P.u θ) p.val z)) :=
  ⟨(P.setting θ).sheet_tangent v p,(P.setting θ).labels_surjective _⟩

end Curvature.Registration.UnitPhase
