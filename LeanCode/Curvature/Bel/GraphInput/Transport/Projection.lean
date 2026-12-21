import Curvature.Bel.GraphInput.Transport.Null

/-!
# Spatial projection on a parametrized graph

For `st:fd021-1:graph-input`, every parameter domain is allowed to be
relative. The Jacobian formula is applied on the measurable parameter
set using the within derivative of spatial projection.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Bel.GraphInput

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

local notation "I" => R.graph.I
local notation "I₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Γ" => R.graph.points
local notation "j" => (Subtype.val : Γ → ChartPoint)
local notation "D₀" => A.data.face c.graph
local notation "μ" => R.graph.spacelike.toSmoothMetric.volumeMeasure e

def projection (R : Region) (p : R.graph.points) : ChartSpace := p.val.2

theorem projection_injective (R : Region) : Function.Injective (projection R) :=
  fun p q he => Subtype.ext (R.graph.graph p.property q.property he)

theorem graph_measurable (R : Region) : MeasurableSet R.graph.points := by
  letI : LocallyCompactSpace R.graph.H := R.graph.I.locallyCompactSpace
  letI : LocallyCompactSpace R.graph.points :=
    ChartedSpace.locallyCompactSpace R.graph.H R.graph.points
  obtain ⟨K,hK,he⟩ := isSigmaCompact_range
    (continuous_subtype_val (p := fun p => p ∈ R.graph.points))
  rw [Subtype.range_coe] at he
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

theorem projection_face : projection R '' face A = Prod.snd '' D₀ := by
  have he : j '' face A = D₀ := by
    rw [face,Subtype.image_preimage_coe,inter_eq_right.mpr (face_subset A)]
  change (Prod.snd ∘ j) '' face A = _
  rw [image_comp,he]

theorem face_height {p : Γ} (hp : p ∈ face A) : (R.height p.val.2,p.val.2) = p.val := by
  change p.val ∈ D₀ at hp
  rw [A.face_graph] at hp
  exact Prod.ext hp.2.2.symm rfl

variable (R) (C : MetricCoordinates R.graph.I R.graph.points)

/-- Ambient differential of the original graph parametrization. -/
def ambientD (x : ChartSpace) : ChartSpace →L[ℝ] ChartPoint :=
  (mfderiv I I₄ j (C.toFun x)).comp (C.paramD x)

def projected (x : ChartSpace) : ChartSpace := projection R (C.toFun x)

def spatialD (x : ChartSpace) : ChartSpace →L[ℝ] ChartSpace :=
  (ContinuousLinearMap.snd ℝ ℝ ChartSpace).comp (ambientD R C x)

theorem projected_deriv {x : ChartSpace} (hx : x ∈ C.source) :
    HasFDerivWithinAt (projected R C) (spatialD R C x) C.source x := by
  have hc := R.graph.smooth.mdifferentiable (by simp) (C.toFun x)
  have hd := (C.parametrization x hx).mdifferentiableWithinAt one_ne_zero
  have he := mfderiv_comp_mfderivWithin x hc hd (C.source_unique x hx).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hf := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (hc.comp_mdifferentiableWithinAt x hd)
  have h : HasFDerivWithinAt (j ∘ C.toFun) (ambientD R C x) C.source x := by
    rw [← show fderivWithin ℝ (j ∘ C.toFun) C.source x = ambientD R C x from he]
    exact hf.hasFDerivWithinAt
  exact hasFDerivAt_snd.comp_hasFDerivWithinAt x h

theorem projected_inj : InjOn (projected R C) C.source :=
  fun _ hx _ hy he => C.toPartialEquiv.injOn hx hy (projection_injective R he)

def patch (E : Set Γ) : Set ChartSpace := C.source ∩ C.toFun ⁻¹' E

theorem patch_measurable {E : Set Γ} (he : MeasurableSet E) : MeasurableSet (patch R C E) :=
  (C.weighted e R.graph.spacelike.toSmoothMetric).patch_measurable he

theorem image_patch {E : Set Γ} (hs : E ⊆ C.target) :
    projected R C '' patch R C E = projection R '' E := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx.2,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨C.invFun p,⟨C.map_target' (hs hp),by
      change C.toFun (C.invFun p) ∈ E
      rwa [C.right_inv' (hs hp)]⟩,congrArg (projection R) (C.right_inv' (hs hp))⟩

theorem projection_measurable {E : Set Γ} (he : MeasurableSet E) (hs : E ⊆ C.target) :
    MeasurableSet (projection R '' E) := by
  rw [← image_patch R C hs]
  exact (patch_measurable R C he).image_of_continuousOn_injOn
    (fun x hx => ((projected_deriv R C hx.1).mono inter_subset_left).continuousWithinAt)
    ((projected_inj R C).mono inter_subset_left)

theorem projected_integral {E : Set Γ} (he : MeasurableSet E) (hs : E ⊆ C.target)
    (f : ChartSpace → ℝ≥0∞) :
    (∫⁻ y in projection R '' E, f y) =
      ∫⁻ x in patch R C E, ENNReal.ofReal |(spatialD R C x).det| * f (projected R C x) := by
  rw [← image_patch R C hs]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume (patch_measurable R C he)
    (fun _ hx => (projected_deriv R C hx.1).mono inter_subset_left)
    ((projected_inj R C).mono inter_subset_left) f

end Curvature.Bel.GraphInput
