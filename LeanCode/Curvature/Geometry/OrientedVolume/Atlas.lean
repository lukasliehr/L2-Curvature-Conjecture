import Curvature.Geometry.OrientedVolume.Basis
import Curvature.Geometry.FoliatedMetric.Signature

/-!
# Orienting the tangent spaces of a normal product

For `st:fm010-3:volume-form`, let the smooth charts of a covering
spatial atlas have positive transition determinants. The time-first
orientation is then independent of the choice of chart at a point.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

/-- The given oriented spatial atlas need not contain the preferred charts. -/
structure PositiveAtlas (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  charts : Set (OpenPartialHomeomorph M E)
  smooth : ∀ χ ∈ charts, χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M
  cover : ∀ x : M, ∃ χ ∈ charts, x ∈ χ.source
  positive : ∀ χ ∈ charts, ∀ ξ ∈ charts, ∀ x ∈ χ.source ∩ ξ.source,
    0 < (fderiv ℝ (ξ ∘ χ.symm) (χ x)).det

variable {χ ξ : OpenPartialHomeomorph M E} {x : M}
    (b : Basis (Fin 3) ℝ E)

/-- The component determinant of the spatial coordinate basis change. -/
theorem coordinate_det (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas S ∞ M) (hy : x ∈ ξ.source) :
    (coordinateBasis hξ hy b).det (coordinateBasis hχ hx b) =
      (fderiv ℝ (ξ ∘ χ.symm) (χ x)).det := by
  let L := (fderiv ℝ (ξ ∘ χ.symm) (χ x)).toLinearMap
  rw [coordinateBasis,Basis.det_map]
  have he : (differential hξ hy).symm.toLinearEquiv.symm ∘ coordinateBasis hχ hx b =
      L ∘ b := by
    funext i
    exact (transition_apply hχ hx hξ hy (b i)).symm
  rw [he,Basis.det_comp,Basis.det_self,mul_one]

/-- An atlas for a local product box, including boxes used to extend a time face. -/
def single (hχ : χ ∈ maximalAtlas S ∞ M) (h : χ.source = univ) : PositiveAtlas E M where
  charts := {χ}
  smooth := by rintro ξ (rfl : ξ = χ); exact hχ
  cover x := ⟨χ,rfl,h.symm ▸ mem_univ x⟩
  positive := by
    rintro ξ (rfl : ξ = χ) ψ (rfl : ψ = ξ) x hx
    have H := transition_apply hχ hx.1 hχ hx.1
    have he : fderiv ℝ (ψ ∘ ψ.symm) (ψ x) = ContinuousLinearMap.id ℝ _ := by
      ext v
      exact (H v).trans (ContinuousLinearEquiv.apply_symm_apply _ _)
    rw [he]
    change 0 < LinearMap.det (LinearMap.id (M := E) (R := ℝ))
    simp

variable (a : PositiveAtlas E M)

/-- Any spatial chart can be used to select a representative of the orientation. -/
def spatial (x : M) : Basis (Fin 3) ℝ (TangentSpace S x) :=
  coordinateBasis (a.smooth _ (a.cover x).choose_spec.1) (a.cover x).choose_spec.2 b

theorem spatial_orientation (hχ : χ ∈ a.charts) (hx : x ∈ χ.source) :
    (coordinateBasis (a.smooth _ hχ) hx b).orientation = (spatial b a x).orientation := by
  rw [Basis.orientation_eq_iff_det_pos,spatial,coordinate_det]
  exact a.positive _ (a.cover x).choose_spec.1 _ hχ x ⟨(a.cover x).choose_spec.2,hx⟩

/-- Positive means positive spatial component determinant in all given charts. -/
def Positive (f : Basis (Fin 3) ℝ (TangentSpace S x)) : Prop :=
  ∀ χ, ∀ hχ : χ ∈ a.charts, ∀ hx : x ∈ χ.source,
    0 < ((coordinateBasis (a.smooth _ hχ) hx b).toMatrix f).det

theorem positive_iff (f : Basis (Fin 3) ℝ (TangentSpace S x)) :
    Positive b a f ↔ f.orientation = (spatial b a x).orientation := by
  constructor
  · intro h
    symm
    rw [Basis.orientation_eq_iff_det_pos,Basis.det_apply]
    exact h _ (a.cover x).choose_spec.1 (a.cover x).choose_spec.2
  · intro h χ hχ hx
    rw [← Basis.det_apply,← Basis.orientation_eq_iff_det_pos,spatial_orientation b a hχ,h]

/-- The product orientation uses time first. -/
def orientation (q : I × M) : Orientation ℝ (TangentSpace A q) (Fin 4) :=
  (timeFirst (spatial b a q.2)).orientation

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem box_basis (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    {q : I × M} (hq : q ∈ (box t χ).source) :
    coordinateBasis (box_atlas t hχ) hq (timeFirst b) =
      timeFirst (coordinateBasis hχ hq.2 b) := by
  ext i
  rw [coordinateBasis_apply,Data.box_inverse t hχ]
  cases i using Fin.cases with
  | zero => simp; exact (timeFirst_zero (coordinateBasis hχ hq.2 b)).symm
  | succ i => simp; exact (timeFirst_succ (coordinateBasis hχ hq.2 b) i).symm

theorem box_orientation (t : I) (hχ : χ ∈ a.charts)
    {q : I × M} (hq : q ∈ (box t χ).source) :
    (coordinateBasis (box_atlas t (a.smooth _ hχ)) hq (timeFirst b)).orientation =
      orientation b a q := by
  rw [box_basis b t (a.smooth _ hχ)]
  exact timeFirst_orientation _ _ (spatial_orientation b a hχ hq.2)

end Curvature.NormalFoliation.OrientedVolume
