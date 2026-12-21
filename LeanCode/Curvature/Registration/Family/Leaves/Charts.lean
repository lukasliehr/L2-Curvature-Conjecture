import Curvature.Registration.Family.Geometry.Region
import Curvature.Registration.Family.Curvature.Basic
import Curvature.Geometry.ChartInverse
import Curvature.Harmonic.RestrictedMetric

/-!
# Smooth coordinates on an open image

For st:fd188-2:caps restrict the parameter domain to an open
subtype, apply the manifold inverse theorem and use injectivity
to show that the chosen inverse is smooth on the entire image.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

open TopologicalSpace

namespace FamilyGeometry

structure Parametrization {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    (P : X → N) (D : Set X) : Prop where
  openSet : IsOpen D
  smooth : ContMDiffOn S S ∞ P D
  injective : InjOn P D
  tangent : ∀ x ∈ D, Function.Injective (mfderiv S S P x)

namespace Parametrization

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {P : X → N} {D : Set X} (H : Parametrization P D)

def patch : Opens X := ⟨D,H.openSet⟩

theorem local_diffeo : IsLocalDiffeomorph S S ∞
    (P ∘ (Subtype.val : H.patch → X)) := by
  have hh : ContMDiff S S ∞ (P ∘ (Subtype.val : H.patch → X)) :=
    H.smooth.comp_contMDiff contMDiff_subtype_val (fun q => q.property)
  intro x
  apply chart_inverse (by simp) hh
  have hd := (H.smooth.contMDiffAt (H.openSet.mem_nhds x.property)).mdifferentiableAt (by simp)
  have he := mfderiv_comp x hd
    ((contMDiff_subtype_val («I» := S) (U := H.patch) (n := ∞) x).mdifferentiableAt (by simp))
  rw [Harmonic.inclusion_derivative] at he
  rw [he]
  have hi := H.tangent _ x.property
  letI := tangent_finite S x.val
  letI := tangent_finite S (P x.val)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv S S P x.val).toLinearMap) rfl).mp hi⟩

include H in
theorem open_image : IsOpen (P '' D) := by
  have he : range (P ∘ (Subtype.val : H.patch → X)) = P '' D := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [← he]
  exact H.local_diffeo.isOpen_range

include H in
theorem inverse_smooth : ContMDiffOn S S ∞ (Function.invFunOn P D) (P '' D) := by
  rintro _ ⟨x,hx,rfl⟩
  let q : H.patch := ⟨x,hx⟩
  have hl := H.local_diffeo q
  have hc : ContMDiffAt S S ∞ (Subtype.val ∘ hl.localInverse) (P x) :=
    (contMDiff_subtype_val («I» := S) (U := H.patch) (n := ∞) _).comp _ hl.localInverse_contMDiffAt
  apply ContMDiffAt.contMDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
  exact (congrArg (Function.invFunOn P D) hy.symm).trans
    (H.injective.leftInvOn_invFunOn (hl.localInverse y).property)

def diffeo : PartialDiffeomorph S S X N ∞ where
  toFun := P
  invFun := Function.invFunOn P D
  source := D
  target := P '' D
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := (Set.surjOn_image P D).mapsTo_invFunOn
  left_inv' _ hx := H.injective.leftInvOn_invFunOn hx
  right_inv' _ hx := (Set.surjOn_image P D).rightInvOn_invFunOn hx
  open_source := H.openSet
  open_target := H.open_image
  contMDiffOn_toFun := H.smooth
  contMDiffOn_invFun := H.inverse_smooth

def chart : MetricCoordinates S N :=
  MetricCoordinates.ofOpen H.diffeo.toOpenPartialHomeomorph
    (H.smooth.of_le (by simp)) (H.inverse_smooth.of_le (by simp))

theorem chart_deriv {x : X} (hx : x ∈ D) :
    H.chart.paramD x = mfderiv S S P x :=
  mfderivWithin_of_mem_nhds (H.openSet.mem_nhds hx)

end Parametrization
end FamilyGeometry
end Curvature.Registration
