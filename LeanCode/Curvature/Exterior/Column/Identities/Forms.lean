import Curvature.Exterior.Column.Identities.Model

/-!
# Cartesian pullback of the normal slice data

For `st:fd094-1:comparison`, the spatial map is the affine
inclusion at the chosen time. The derivative of the restricted
normal is the ambient derivative on this inclusion. In particular
the sign and the time-face derivative are those of the original
normal metric.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column.Identities

open Einstein (X SpatialVector Sym point)
open Einstein.BottomConstraints (NormalExtension ambient domain Data inclusion_derivative)
open Einstein.CanonicalData (sliceIn sliceIn_axis)
open Sobolev (axis)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)
local notation "T" => Einstein.BottomConstraints.normal

attribute [local instance] charts leafManifold

theorem spatial_mfderiv (t : ℝ) (x v : SpatialVector) :
    mfderiv S₃ D₄ (Temporal.ambient labels t) x v = sliceIn v := by
  change mfderiv S₃ D₄ (point t) x v = _
  rw [mfderiv_eq_fderiv,(inclusion_derivative t x).fderiv]
  rfl

variable {S t : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (P : Temporal.Parametrization D₄ (ambientMetric A) times clock labels)
    (h : Temporal.Space D₄ (ambientMetric A) times clock)
    (he : ∀ z, normal D₄ (ambientMetric A) clock z = T A.N z)

include ha

theorem metric (ht : t ∈ Icc 0 S) :
    P.metric t = RicciCoordinates.field (fun x => (g (point t x)).val) := by
  funext x
  ext u v
  rw [Temporal.Parametrization.metric,inducedField_apply,spatial_mfderiv,spatial_mfderiv]
  change ambient A.N A.G (point t x) (point 0 u) (point 0 v) = _
  have hx : point t x ∈ domain S univ ∩ A.V :=
    ⟨Einstein.BottomConstraints.mem_domain.mpr ⟨ht,mem_univ _⟩,ha.ge (mem_univ _)⟩
  rw [A.agree hx,Einstein.BottomConstraints.ambient_spatial]
  rfl

include he

theorem second (d : Data S univ n g) (ht : t ∈ Icc 0 S) :
    P.second h t = RicciCoordinates.field
      (fun x => Einstein.BottomConstraints.second (domain S univ) n g (point t x)) := by
  funext x
  refine Graph.axis_ext fun i => Graph.axis_ext fun j => ?_
  have hx : point t x ∈ domain S univ ∩ A.V :=
    ⟨Einstein.BottomConstraints.mem_domain.mpr ⟨ht,mem_univ _⟩,ha.ge (mem_univ _)⟩
  have hd := (P.smooth t (mem_univ _)).mdifferentiable (by simp) x
  have hn := normal_field A ha he
  have hy := h.slab.metric.toSmoothMetric.derivativeAlong_restrict hd hn (axis i)
  have he' : P.second h t x (axis i) (axis j) =
      -ambientMetric A (point t x)
        (h.slab.metric.toSmoothMetric.vectorDerivative (normal D₄ (ambientMetric A) clock)
          (point t x) (mfderiv S₃ D₄ (Temporal.ambient labels t) x (axis i)))
        (mfderiv S₃ D₄ (Temporal.ambient labels t) x (axis j)) := by
    refine (P.second_apply h t x (axis i) (axis j)).trans ?_
    exact congrArg (fun y => -ambientMetric A (point t x) y
      (mfderiv S₃ D₄ (Temporal.ambient labels t) x (axis j))) hy
  refine he'.trans ?_
  rw [spatial_mfderiv,spatial_mfderiv,sliceIn_axis,sliceIn_axis,
    derivative A ha h.slab.metric.toSmoothMetric he]
  exact (A.second_eq d hx i j).symm.trans (RicciCoordinates.form_axis _ i j).symm

end Curvature.Exterior.Column.Identities
