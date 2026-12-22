import Curvature.Geometry.VectorFields
import Curvature.Geometry.LocalInverse

/-!
# Tangential part of the ambient connection

Part 10, `st:fm102-1:induced-connection`. The source has no boundary.
The ambient metric is represented on an open neighbourhood, also at a
face. No part of the argument needs a normal frame or a choice of sign
for the normal metric. We work with the inclusion in arbitrary charts,
so its second derivative must be kept in the connection formula.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical.InducedConnection

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Orthogonal projection written with values in the source space. -/
def project (L : Lin E F) (g : Lin E (Lin E ℝ)) (h : Lin F (Lin F ℝ)) : Lin F E :=
  g.inverse.comp ((L.precomp ℝ).comp h)

theorem project_pair {g : Lin E (Lin E ℝ)} (hg : g.IsInvertible)
    (L : Lin E F) (h : Lin F (Lin F ℝ)) (w : F) (v : E) :
    g (project L g h w) v = h w (L v) := by
  rw [project, ContinuousLinearMap.comp_apply, hg.self_apply_inverse]
  rfl

/-- Smooth parametrization with the induced metric, in any codimension.
Nondegeneracy suffices in place of positive definiteness. -/
structure InChart (f : E → F) (g : E → Lin E (Lin E ℝ)) (h : F → Lin F (Lin F ℝ))
    (U : Set E) (V : Set F) : Prop where
  source : IsMetricOn g U
  target : IsMetricOn h V
  smooth : ContDiffOn ℝ ∞ f U
  mapsTo : MapsTo f U V
  metric : ∀ x ∈ U, ∀ u v, g x u v = h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

namespace InChart

variable {x : E} {U : Set E} {V : Set F}
    {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {f : E → F} (P : InChart f g h U V)

include P

theorem project_tangent (hx : x ∈ U) (v : E) :
    project (fderiv ℝ f x) (g x) (h (f x)) (fderiv ℝ f x v) = v := by
  apply (P.source.invertible x hx).injective
  exact ContinuousLinearMap.ext fun w =>
    (project_pair (P.source.invertible x hx) _ _ _ _).trans (P.metric x hx v w).symm

theorem normal (hx : x ∈ U) (w : F) (v : E) :
    h (f x) (w - fderiv ℝ f x (project (fderiv ℝ f x) (g x) (h (f x)) w))
      (fderiv ℝ f x v) = 0 := by
  rw [map_sub, sub_apply, ← P.metric x hx, project_pair (P.source.invertible x hx), sub_self]

theorem smooth_project [CompleteSpace E] :
    ContDiffOn ℝ ∞ (fun x => project (fderiv ℝ f x) (g x) (h (f x))) U := by
  have hd := P.smooth.fderiv_of_isOpen P.source.isOpen (m := ∞) (by simp)
  let L : Lin (Lin E F) (Lin (Lin F ℝ) (Lin E ℝ)) := (ContinuousLinearMap.compL ℝ E F ℝ).flip
  have hp := L.contDiff.comp_contDiffOn hd
  exact P.source.smooth_inverse.clm_comp (hp.clm_comp (P.target.smooth.comp P.smooth P.mapsTo))

theorem smooth_at (hx : x ∈ U) : ContDiffAt ℝ ∞ f x :=
  P.smooth.contDiffAt (P.source.isOpen.mem_nhds hx)

theorem smooth_df (hx : x ∈ U) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  (P.smooth.fderiv_of_isOpen P.source.isOpen (by simp)).contDiffAt (P.source.isOpen.mem_nhds hx)

theorem hessian_symm (hx : x ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  (P.smooth_at hx).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v

theorem metric_deriv (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w =
      h (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) +
      (h (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        fderiv ℝ h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hdg := ((P.source.smooth.contDiffAt (P.source.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hdh := ((P.target.smooth.contDiffAt (P.target.isOpen.mem_nhds
    (P.mapsTo hx))).differentiableAt (by simp)).hasFDerivAt
  have hdf := ((P.smooth_at hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.smooth_df hx).differentiableAt (by simp)).hasFDerivAt
  have hl := hasFDerivAt_eval (hasFDerivAt_eval hdg v) w
  have hr := ((hdh.comp x hdf).clm_apply (hasFDerivAt_eval hddf v)).clm_apply
    (hasFDerivAt_eval hddf w)
  have he := hasFDerivAt_unique_on (P.source.isOpen.uniqueDiffOn x hx) hx hl hr
    (fun y hy => P.metric y hy v w)
  exact DFunLike.congr_fun he u

/-- The Christoffel transformation law tested against an arbitrary
tangent vector. The part left undetermined is precisely normal. -/
theorem christoffel_pair (hx : x ∈ U) (u v w : E) :
    g x (christoffel g x u v) w =
      h (f x) (fderiv ℝ (fderiv ℝ f) x u v +
        christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) (fderiv ℝ f x w) := by
  rw [P.source.christoffel_lower hx, map_add, add_apply,
    P.target.christoffel_lower (P.mapsTo hx), P.metric_deriv hx, P.metric_deriv hx,
    P.metric_deriv hx, P.hessian_symm hx v u, P.hessian_symm hx w u, P.hessian_symm hx w v,
    P.target.symm (f x) (P.mapsTo hx) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w)]
  ring

theorem project_christoffel (hx : x ∈ U) (u v : E) :
    project (fderiv ℝ f x) (g x) (h (f x))
      (fderiv ℝ (fderiv ℝ f) x u v +
        christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)) = christoffel g x u v := by
  apply (P.source.invertible x hx).injective
  exact ContinuousLinearMap.ext fun w =>
    (project_pair (P.source.invertible x hx) _ _ _ _).trans (P.christoffel_pair hx u v w).symm

/-- Every smooth tangent field has a local smooth ambient extension.
In arbitrary charts a left inverse is obtained by projecting onto the
tangent space at the base point and applying the inverse function theorem. -/
theorem exists_extension [FiniteDimensional ℝ E] (hx : x ∈ U) {Y : E → E}
    (hY : ContDiffOn ℝ ∞ Y U) :
    ∃ (Z : F → F) (S : Set F), IsOpen S ∧ f x ∈ S ∧ ContDiffOn ℝ ∞ Z S ∧
      ∀ᶠ y in 𝓝 x, Z (f y) = fderiv ℝ f y (Y y) := by
  let L := project (fderiv ℝ f x) (g x) (h (f x))
  have hd : fderiv ℝ (L ∘ f) x = ContinuousLinearMap.id ℝ E := by
    rw [(L.hasFDerivAt.comp x ((P.smooth_at hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun u => P.project_tangent hx u
  obtain ⟨e, he, hx', hs, _, hi⟩ := smoothLocalInverse_of_injective P.source.isOpen hx
    (L.contDiff.comp_contDiffOn P.smooth) (by simp) (by rw [hd]; exact Function.injective_id)
  refine ⟨(fun y => fderiv ℝ f y (Y y)) ∘ e.symm ∘ L, L ⁻¹' e.target,
    e.open_target.preimage L.continuous, ?_, ?_, ?_⟩
  · exact show (L ∘ f) x ∈ e.target from he ▸ e.map_source hx'
  · have hZ := (P.smooth.fderiv_of_isOpen P.source.isOpen (m := ∞) (by simp)).clm_apply hY
    exact hZ.comp (hi.comp L.contDiff.contDiffOn (fun _ hz => hz))
      (fun _ hz => hs (e.map_target hz))
  · filter_upwards [e.open_source.mem_nhds hx'] with y hy
    simp only [Function.comp_apply]
    rw [show e.symm (L (f y)) = y by simpa only [he, Function.comp_apply] using e.left_inv hy]

/-- Project the ambient derivative along the parametrization, before
making any choice of extension. -/
theorem vector_along (hx : x ∈ U) {Y : E → E} (hY : DifferentiableAt ℝ Y x) (u : E) :
    fderiv ℝ Y x u + christoffel g x u (Y x) =
      project (fderiv ℝ f x) (g x) (h (f x))
        (fderiv ℝ (fun y => fderiv ℝ f y (Y y)) x u +
          christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x (Y x))) := by
  have hd := ((P.smooth_df hx).differentiableAt (by simp)).hasFDerivAt.clm_apply hY.hasFDerivAt
  rw [hd.fderiv]
  change _ = project _ _ _ (fderiv ℝ f x (fderiv ℝ Y x u) +
    fderiv ℝ (fderiv ℝ f) x u (Y x) + _)
  rw [add_assoc, map_add, P.project_tangent hx, P.project_christoffel hx]

/-- Every ambient extension has the same full derivative in a tangent
direction. The within-derivative allows a one-sided ambient chart. -/
theorem extension_derivative (hx : x ∈ U) {S : Set F} (hs : ∀ᶠ y in 𝓝 x, f y ∈ S)
    {Y : E → E} {Z : F → F} (hZ : DifferentiableWithinAt ℝ Z S (f x))
    (he : ∀ᶠ y in 𝓝 x, Z (f y) = fderiv ℝ f y (Y y)) (u : E) :
    fderivWithin ℝ Z S (f x) (fderiv ℝ f x u) +
        christoffel h (f x) (fderiv ℝ f x u) (Z (f x)) =
      fderiv ℝ (fun y => fderiv ℝ f y (Y y)) x u +
        christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x (Y x)) := by
  have hd := hZ.hasFDerivWithinAt.comp_hasFDerivAt x
    ((P.smooth_at hx).differentiableAt (by simp)).hasFDerivAt hs
  have he' : Z ∘ f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Y y) := he
  rw [← he'.fderiv_eq (𝕜 := ℝ), hd.fderiv, he.self_of_nhds]
  rfl

theorem vector_extension (hx : x ∈ U) {S : Set F} (hs : ∀ᶠ y in 𝓝 x, f y ∈ S)
    {Y : E → E} {Z : F → F} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableWithinAt ℝ Z S (f x))
    (he : ∀ᶠ y in 𝓝 x, Z (f y) = fderiv ℝ f y (Y y)) (u : E) :
    fderiv ℝ Y x u + christoffel g x u (Y x) =
      project (fderiv ℝ f x) (g x) (h (f x))
        (fderivWithin ℝ Z S (f x) (fderiv ℝ f x u) +
          christoffel h (f x) (fderiv ℝ f x u) (Z (f x))) := by
  rw [P.extension_derivative hx hs hZ he]
  exact P.vector_along hx hY u

end InChart

end Curvature.Optical.InducedConnection
