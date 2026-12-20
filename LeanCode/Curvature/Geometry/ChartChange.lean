import Curvature.Geometry.Christoffel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Changing coordinates at an interior point or a face

The equality of metrics need only hold on the original side. The open representatives
of the coordinate map and the two metrics can be chosen independently.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {s U : Set E} {V : Set F}

/-- Evaluation at a fixed vector commutes with the derivative. -/
theorem hasFDerivAt_eval {A : E → Lin F G} {D : Lin E (Lin F G)}
    (h : HasFDerivAt A D x) (v : F) : HasFDerivAt (fun y => A y v) (D.flip v) x := by
  simpa using h.clm_apply (hasFDerivAt_const v x)

/-- Compare derivatives of two ambient representatives knowing only equality on a side. -/
theorem hasFDerivAt_unique_on {a b : E → F} {A B : Lin E F}
    (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (ha : HasFDerivAt a A x) (hb : HasFDerivAt b B x) (he : EqOn a b s) : A = B := by
  rw [← ha.hasFDerivWithinAt.fderivWithin hs, ← hb.hasFDerivWithinAt.fderivWithin hs]
  exact fderivWithin_congr he (he hx)

/-- A smooth equal-dimensional pullback on the given side. The target need not be
a half-space and the image of the face may be an interior cut. -/
structure MetricPullbackOn (f : E → F) (g : E → Lin E (Lin E ℝ)) (h : F → Lin F (Lin F ℝ))
    (s U : Set E) (V : Set F) : Prop where
  source : IsMetricOn g U
  target : IsMetricOn h V
  smooth : ContDiffOn ℝ ∞ f U
  unique : UniqueDiffOn ℝ s
  subset : s ⊆ U
  mapsTo : MapsTo f s V
  dim : Module.finrank ℝ E = Module.finrank ℝ F
  metric : ∀ x ∈ s, ∀ u v, g x u v = h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

namespace MetricPullbackOn

variable {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {f : E → F} (P : MetricPullbackOn f g h s U V)

include P

theorem injective (hx : x ∈ s) : Function.Injective (fderiv ℝ f x) := by
  intro u v huv
  apply (P.source.invertible x (P.subset hx)).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [P.metric x hx, P.metric x hx, huv]

theorem surjective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hx : x ∈ s) :
    Function.Surjective (fderiv ℝ f x) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f x).toLinearMap) P.dim).mp (P.injective hx)

theorem invertible [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hx : x ∈ s) :
    (fderiv ℝ f x).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    ⟨P.injective hx, P.surjective hx⟩).toContinuousLinearEquiv, rfl⟩

theorem contDiffAt (hx : x ∈ s) : ContDiffAt ℝ ∞ f x :=
  P.smooth.contDiffAt (P.source.isOpen.mem_nhds (P.subset hx))

theorem contDiffAt_fderiv (hx : x ∈ s) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  (P.smooth.fderiv_of_isOpen P.source.isOpen (by simp)).contDiffAt
    (P.source.isOpen.mem_nhds (P.subset hx))

theorem hessian_symm (hx : x ∈ s) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  (P.contDiffAt hx).isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) u v

/-- Differentiate the pullback equality, including both moving inputs. -/
theorem metric_deriv (hx : x ∈ s) (u v w : E) :
    fderiv ℝ g x u v w =
      h (f x) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) +
      (h (f x) (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        fderiv ℝ h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hdg := ((P.source.smooth.contDiffAt (P.source.isOpen.mem_nhds
    (P.subset hx))).differentiableAt (by simp)).hasFDerivAt
  have hdh := ((P.target.smooth.contDiffAt (P.target.isOpen.mem_nhds
    (P.mapsTo hx))).differentiableAt (by simp)).hasFDerivAt
  have hdf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have hl := hasFDerivAt_eval (hasFDerivAt_eval hdg v) w
  have hr := ((hdh.comp x hdf).clm_apply (hasFDerivAt_eval hddf v)).clm_apply
    (hasFDerivAt_eval hddf w)
  have he := hasFDerivAt_unique_on (P.unique x hx) hx hl hr (fun y hy => P.metric y hy v w)
  exact DFunLike.congr_fun he u

/-- Part 2, `sc:geometry:connection-transition`, including the inhomogeneous Hessian term.
Sending the source coefficients forward avoids choosing an inverse chart. -/
theorem christoffel_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hx : x ∈ s) (u v : E) :
    fderiv ℝ f x (christoffel g x u v) =
      fderiv ℝ (fderiv ℝ f) x u v +
        christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  apply (P.target.invertible (f x) (P.mapsTo hx)).injective
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := P.surjective hx z
  rw [← P.metric x hx, P.source.christoffel_lower (P.subset hx), map_add,
    add_apply, P.target.christoffel_lower (P.mapsTo hx),
    P.metric_deriv hx, P.metric_deriv hx, P.metric_deriv hx, P.hessian_symm hx v u,
    P.hessian_symm hx w u, P.hessian_symm hx w v,
    P.target.symm (f x) (P.mapsTo hx) (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w)]
  ring

end MetricPullbackOn

end Curvature.Chart
