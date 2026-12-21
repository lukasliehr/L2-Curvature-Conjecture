import Curvature.Geometry.Temporal.Parametrization
import Curvature.Geometry.InclusionScaling
import Curvature.Introduction.Maximal

/-!
# Geometric fields of a normal parametrization

Definition 10.47. The electric field uses the normal in the first
and third slots. The metric and second form live on the label space,
with no choice of frame and no extension of a leaf derivative.

See `st:fd010-1:normal-data`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

namespace Parametrization

def metric (_P : Parametrization I g J t F) (s : ℝ) : BilinearField S N :=
  inducedField S I (ambient F s) g

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)]

def second (_P : Parametrization I g J t F) (h : Space I g J t)
    (s : ℝ) : BilinearField S N :=
  Hypersurface.secondForm S I h.slab.metric.toSmoothMetric (ambient F s)
    (fun x => normal I g t (F (s,x)))

def electric (_P : Parametrization I g J t F) (h : Space I g J t)
    (s : ℝ) (x : N) (u v : TangentSpace S x) : ℝ :=
  let T := normal I g t (F (s,x))
  h.slab.metric.four (F (s,x)) T (mfderiv S I (ambient F s) x u)
    T (mfderiv S I (ambient F s) x v)

variable (P : Parametrization I g J t F) (h : Space I g J t)

theorem second_apply (s : ℝ) (x : N) (u v : TangentSpace S x) :
    P.second h s x u v =
      -g (F (s,x)) (Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric
        (ambient F s) (fun y => normal I g t (F (s,y))) x u) (mfderiv S I (ambient F s) x v) :=
  Hypersurface.secondForm_apply S I h.slab.metric.toSmoothMetric _ _ _ _ _

include h in
omit [IsManifold I ∞ M] in
theorem metric_pullback (s : J) :
    P.metric s = inducedField S S (P.map s) (inducedField S I (inclusion J t s) g) := by
  funext x
  ext u v
  rw [metric,inducedField_apply,inducedField_apply,inducedField_apply, P.tangent h]
  rfl

variable [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
include h

theorem positive (s : J) (x : N) (u : TangentSpace S x) (hu : u ≠ 0) :
    0 < P.metric s x u u := by
  rw [P.metric_pullback h,inducedField_apply]
  exact h.slab.slice_positive s (P.map s x) _
    ((map_ne_zero_iff _ (P.derivative_bijective h s x).1).mpr hu)

theorem riemannian (s : J) : IsRiemannian S (P.metric s) := by
  refine ⟨smooth_inducedField h.slab.metric.toSmoothMetric
    ((P.smooth s.val s.property).mdifferentiable (by simp))
    (chartExtensions_of_smooth (P.smooth s.val s.property)) ?_, P.positive h s⟩
  intro x u v huv
  by_contra hn
  have hp := P.positive h s x (u - v) (sub_ne_zero.mpr hn)
  change P.metric s x u = P.metric s x v at huv
  rw [map_sub (P.metric s x),huv,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

def mean (P : Parametrization I g J t F) (h : Space I g J t) (s : J) : N → ℝ :=
  Initial.trace (P.riemannian h s) (P.second h s)

end Parametrization
end Curvature.Temporal
