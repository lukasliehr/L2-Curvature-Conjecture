import Curvature.Geometry.CurvatureTransport
import Curvature.Geometry.MetricExtension
import Mathlib.LinearAlgebra.Trace

/-!
# Ricci and scalar curvature

We implement the trace convention of `st:geometry:ricci-def`. The two curvature
directions come first in `curvatureOp`. With `v,w` fixed, the endomorphism whose
trace is taken sends `u` to `R(u,v)w`.
-/

open Module Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Trace as a continuous functional on the space of endomorphisms. -/
def traceL : Lin (Lin E E) ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ E).comp
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := E)).symm.toLinearMap)

theorem traceL_apply (L : Lin E E) :
    traceL (E := E) L = LinearMap.trace ℝ E L.toLinearMap := rfl

theorem traceL_eq_of_intertwines {A : Lin E E} {B : Lin F F} {L : Lin E F}
    (hL : L.IsInvertible) (he : ∀ u, L (A u) = B (L u)) :
    traceL (E := E) A = traceL (E := F) B := by
  obtain ⟨e, rfl⟩ := hL
  have hc : e.toLinearEquiv.conj A.toLinearMap = B.toLinearMap := by
    ext v
    rw [LinearEquiv.conj_apply_apply]
    change e (A (e.symm v)) = B v
    exact (he (e.symm v)).trans (congrArg B (e.apply_symm_apply v))
  rw [traceL_apply, traceL_apply, ← hc, LinearMap.trace_conj']

/-- Fix the second and third arguments of the mixed curvature operator. -/
def ricciEnd (g : E → Form E) (x : E) : Lin E (Lin E (Lin E E)) :=
  (flipOp (E := E) (F := E)).comp
    ((flipOp (E := E) (F := Lin E E)) (curvatureOp (christoffel g) x))

omit [FiniteDimensional ℝ E] in
theorem ricciEnd_apply (g : E → Form E) (x u v w : E) :
    ricciEnd g x v w u = curvatureOp (christoffel g) x u v w := rfl

/-- The covariant Ricci tensor. -/
def ricci (g : E → Form E) (x : E) : Form E :=
  (ContinuousLinearMap.compL ℝ E (Lin E E) ℝ (traceL (E := E))).comp (ricciEnd g x)

theorem ricci_apply (g : E → Form E) (x v w : E) :
    ricci g x v w = LinearMap.trace ℝ E (ricciEnd g x v w).toLinearMap := rfl

/-- Scalar curvature is the trace after raising one index of Ricci. -/
def scalarCurvature (g : E → Form E) (x : E) : ℝ :=
  traceL (E := E) ((g x).inverse.comp (ricci g x))

variable {g : E → Form E} {h : F → Form F} {U s : Set E} {V : Set F} {x : E} {f : E → F}

theorem IsMetricOn.smooth_ricci (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (ricci g) U := by
  letI := FiniteDimensional.complete ℝ E
  have hR := contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel
  have h₁ := (flipOp (E := E) (F := Lin E E)).contDiff.comp_contDiffOn hR
  have h₂ : ContDiffOn ℝ ∞ (fun _ : E => flipOp (E := E) (F := E)) U := contDiffOn_const
  let C : Lin (Lin E (Lin E E)) (Lin E ℝ) :=
    ContinuousLinearMap.compL ℝ E (Lin E E) ℝ (traceL (E := E))
  have h₃ : ContDiffOn ℝ ∞ (fun _ : E => C) U := contDiffOn_const
  exact h₃.clm_comp (h₂.clm_comp h₁)

theorem IsMetricOn.smooth_scalarCurvature (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (scalarCurvature g) U := by
  letI := FiniteDimensional.complete ℝ E
  exact (traceL (E := E)).contDiff.comp_contDiffOn (hg.smooth_inverse.clm_comp hg.smooth_ricci)

/-- Ricci transport, including an attained time face. -/
theorem MetricPullbackOn.ricci_map (P : MetricPullbackOn f g h s U V)
    (hx : x ∈ s) (v w : E) :
    ricci g x v w = ricci h (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) :=
  traceL_eq_of_intertwines (A := ricciEnd g x v w)
    (B := ricciEnd h (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) (P.invertible hx)
    (fun u => P.curvatureOp_map hx u v w)

/-- Scalar curvature is unchanged by a change of chart or a local isometry. -/
theorem MetricPullbackOn.scalarCurvature_map (P : MetricPullbackOn f g h s U V)
    (hx : x ∈ s) : scalarCurvature g x = scalarCurvature h (f x) := by
  unfold scalarCurvature
  apply traceL_eq_of_intertwines (P.invertible hx)
  intro u
  apply (P.target.invertible (f x) (P.mapsTo hx)).injective
  ext w
  obtain ⟨v, rfl⟩ := P.surjective hx w
  rw [← P.metric x hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (P.source.invertible x (P.subset hx)).self_apply_inverse,
    (P.target.invertible (f x) (P.mapsTo hx)).self_apply_inverse, P.ricci_map hx]

end Curvature.Chart
