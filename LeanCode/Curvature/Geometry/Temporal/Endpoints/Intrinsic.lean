import Curvature.Geometry.Temporal.Endpoints.Evolution
import Curvature.Geometry.Temporal.Acceleration
import Curvature.Geometry.Temporal.ProperTime

/-!
# Frame and normal acceleration at arbitrary times

Lemma 10.49. The derivative in real clock time is computed before
changing to proper time. The comparison with the spatial gradient holds
at both endpoints of the original interval.

See `st:fd010-1:normal-velocity`, `st:geometry:normal-parametrization-identities`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)
open Parameter (OnBoxes Regular)

namespace Parametrization
open Sobolev (axis)
open Atlas (constantField)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)

    {χ : OpenPartialHomeomorph N X} {s s₀ : ℝ} {x : N}

theorem frame_evolution (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (i : Fin 3) :
    P.timeD h (P.frame χ i) s x =
      mvfderiv S (lapse I g t ∘ ambient F s) x (constantField χ (axis i) x) • normal I g t (F (s,x)) +
      lapse I g t (F (s,x)) •
        Hypersurface.derivativeAlong S I h.slab.metric.toSmoothMetric (fun y => F (s,y))
          (fun y => normal I g t (F (s,y))) x (constantField χ (axis i) x) := by
  obtain ⟨U,A⟩ := h.slab.metric.representative_spec (F (s,x))
  have he : inLabels F χ (s,χ x) = F (s,x) := by simp only [inLabels,χ.left_inv hx]
  have B : MetricRepresentative I g (F (s,x)) (inLabels F χ (s,χ x))
      (h.slab.metric.toSmoothMetric.representative (F (s,x))) U := by rw [he]; exact A
  refine P.timeD_frame h hχ hs hx A i ?_
  have H := P.frame_time h hχ (z := (s,χ x)) ⟨hs,χ.map_source hx⟩ B i
  simp only [he] at H
  exact H

theorem acceleration (hs : s ∈ J.carrier) (x : N) :
    P.timeD h (fun z => normal I g t (F z)) s x =
      mfderiv S I (ambient F s) x (gradient S (P.metric s) (lapse I g t ∘ ambient F s) x) := by
  let χ := chartAt X x
  have hχ : χ ∈ maximalAtlas S ∞ N := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨U,A⟩ := h.slab.metric.representative_spec (F (s,x))
  have he : inLabels F χ (s,χ x) = F (s,x) := by simp only [inLabels,χ.left_inv hx]
  have B : MetricRepresentative I g (F (s,x)) (inLabels F χ (s,χ x))
      (h.slab.metric.toSmoothMetric.representative (F (s,x))) U := by rw [he]; exact A
  refine P.timeD_normal h hχ hs hx A ?_
  have H := P.normal_time h hχ (z := (s,χ x)) ⟨hs,χ.map_source hx⟩ B
  simp only [he] at H
  exact H

theorem proper_time_acceleration (hs₀ : s₀ ∈ J.carrier) (hs : s ∈ J.carrier) (x : N) :
    (P.rate_positive h x).properD hs₀ hs h.slab.metric.toSmoothMetric
      (fun r => F (r,x)) (fun r => normal I g t (F (r,x))) =
    mfderiv S I (ambient F s) x
      (gradient S (P.metric s) (Real.log ∘ lapse I g t ∘ ambient F s) x) :=
  P.proper_acceleration_log h hs₀ hs x (P.acceleration h hs x)

end Parametrization
end Curvature.Temporal
