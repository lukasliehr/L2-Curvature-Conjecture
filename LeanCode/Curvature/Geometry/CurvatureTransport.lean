import Curvature.Geometry.Curvature
import Curvature.Geometry.TensorTransport
import Mathlib.Tactic.Abel

/-!
# Curvature transport at a face

The two metrics need only agree under the pullback on the allowed side. Taking
ordinary ambient derivatives of their extensions is justified there by uniqueness.
Differentiating the coordinate change for the connection and antisymmetrizing
cancels the extra second and third derivatives of the map.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart.MetricPullbackOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : E} {s U : Set E} {V : Set F}
    {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {f : E → F} (P : MetricPullbackOn f g h s U V)

include P

/-- Differentiate the inhomogeneous connection transformation, with the original
two inputs fixed. The resulting equation still has a third derivative of `f`. -/
theorem christoffel_map_deriv (hx : x ∈ s) (u v w : E) :
    fderiv ℝ f x (fderiv ℝ (christoffel g) x u v w) +
      fderiv ℝ (fderiv ℝ f) x u (christoffel g x v w) =
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w +
      (christoffel h (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) +
      (christoffel h (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        fderiv ℝ (christoffel h) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w))) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  have hdg := ((P.source.smooth_christoffel.contDiffAt (P.source.isOpen.mem_nhds
    (P.subset hx))).differentiableAt (by simp)).hasFDerivAt
  have hdh := ((P.target.smooth_christoffel.contDiffAt (P.target.isOpen.mem_nhds
    (P.mapsTo hx))).differentiableAt (by simp)).hasFDerivAt
  have hdf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have h₃ := (((P.contDiffAt_fderiv hx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have hl := hddf.clm_apply (hasFDerivAt_eval (hasFDerivAt_eval hdg v) w)
  have hr := (hasFDerivAt_eval (hasFDerivAt_eval h₃ v) w).add
    (((hdh.comp x hdf).clm_apply (hasFDerivAt_eval hddf v)).clm_apply
      (hasFDerivAt_eval hddf w))
  have he := hasFDerivAt_unique_on (P.unique x hx) hx hl hr
    (fun _ hy => P.christoffel_map hy v w)
  exact DFunLike.congr_fun he u

/-- The extra terms disappear from the antisymmetric coordinate curvature. -/
theorem curvatureOp_map (hx : x ∈ s) (u v w : E) :
    fderiv ℝ f x (curvatureOp (christoffel g) x u v w) =
      curvatureOp (christoffel h) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)
        (fderiv ℝ f x w) := by
  have hd₃ := (P.contDiffAt_fderiv hx).isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) v u
  rw [curvatureOp_apply, curvatureOp_apply, map_sub, map_add, map_add,
    P.christoffel_map hx u (christoffel g x v w),
    P.christoffel_map hx v (christoffel g x u w),
    P.christoffel_map hx v w, P.christoffel_map hx u w,
    map_add, map_add, ← add_assoc, P.christoffel_map_deriv hx u v w,
    ← add_assoc (fderiv ℝ f x (fderiv ℝ (christoffel g) x v u w)),
    P.christoffel_map_deriv hx v u w, hd₃, P.hessian_symm hx v u]
  abel

/-- Pullback equality for all four covariant slots, using the order
`R(u,v,z,w) = g(R(u,v)w,z)`. -/
theorem curvature_map (hx : x ∈ s) (v : Fin 4 → E) :
    curvature g x v = curvature h (f x) (fun i => fderiv ℝ f x (v i)) := by
  rw [curvature_apply, curvature_apply, P.metric x hx, P.curvatureOp_map hx]

/-- The all-ambient identity of `st:fm203-1:isometry` in charts, up to and including
a source face. The target point can be on a face or in the interior. -/
theorem curvatureJet_map (j : ℕ) (hx : x ∈ s) (v : Fin (4 + j) → E) :
    curvatureJet g j x v =
      curvatureJet h j (f x) (fun i => fderiv ℝ f x (v i)) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  exact P.covJet_map P.source.smooth_curvature P.target.smooth_curvature
    (fun _ hy => P.curvature_map hy) j x hx v

end Curvature.Chart.MetricPullbackOn
