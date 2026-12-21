import Curvature.Geometry.NormalEvolution.Second
import Curvature.Geometry.NormalEvolution.Trace

/-!
# Evolution in a normal chart with one time derivative

Lemma `st:fd010-1:normal-second-form`. These identities hold at each
point of an open parameter domain. In particular they apply on any open
parameter box of a normal parametrization of spacelike hypersurfaces.
The trace is taken against the actual inverse of the induced metric.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution

open AlongMap

variable {d : ℕ} {O : Set (Param d)} {x : Param d}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {X : Param d → M} {T : Field E X} {n : Param d → ℝ}
    (h : Data g O X T n) (hg : SmoothMetric 𝓘(ℝ,E) g)

include h hg

theorem Data.trace_electric (hx : x ∈ O) :
    contract (metric g X x) (electric hg T x) = hg.ricciValue (X x) (T x) (T x) :=
  electric_trace (v := fun i => tangent E X i x)
    hg h.dimension (h.unit x hx) (h.orthogonal x hx) (h.spacelike x hx) (fun _ _ => rfl)

theorem Data.inverse_time (hx : x ∈ O) (i j : Fin d) :
    HasLineDerivAt ℝ (fun y => (metric g X y)⁻¹ i j)
      (2*n x * ((metric g X x)⁻¹ * second hg T x * (metric g X x)⁻¹) i j) x (time d) :=
  inverse_evolution (h.spacelike x hx) (h.metric_time hg hx) i j

theorem Data.mean_time (hx : x ∈ O) :
    HasLineDerivAt ℝ (mean hg T)
      (-laplacian (metric g X) n x + n x * normSq (metric g X x) (second hg T x) +
        n x * hg.ricciValue (X x) (T x) (T x)) x (time d) :=
  (trace_evolution (h.spacelike x hx) (h.second_symm hg hx) (h.metric_time hg hx)
    (h.second_time hg hx) (h.trace_electric hg hx)).2

/-- Symmetry, frame evolution, metric evolution and the two curvature
evolution formulas with only first time derivatives. -/
theorem normal_second_form (hx : x ∈ O) :
    (second hg T x).IsSymm ∧
    (∀ i, D hg (time d) (tangent E X i) x =
      part (space i) n x • T x + n x • D hg (space i) T x) ∧
    D hg (time d) T x = (∑ i, ∑ j,
      ((metric g X x)⁻¹ i j * part (space i) n x) • tangent E X j x) ∧
    (∀ i j, HasLineDerivAt ℝ (fun y => metric g X y i j)
      (-2*n x * second hg T x i j) x (time d)) ∧
    (∀ i j, HasLineDerivAt ℝ (fun y => (metric g X y)⁻¹ i j)
      (2*n x * ((metric g X x)⁻¹ * second hg T x * (metric g X x)⁻¹) i j) x (time d)) ∧
    (∀ i j, HasLineDerivAt ℝ (fun y => second hg T y i j)
      (-hessian (metric g X) n x i j + n x * electric hg T x i j -
        n x * (second hg T x * (metric g X x)⁻¹ * second hg T x) i j) x (time d)) ∧
    HasLineDerivAt ℝ (mean hg T)
      (-laplacian (metric g X) n x + n x * normSq (metric g X x) (second hg T x) +
        n x * hg.ricciValue (X x) (T x) (T x)) x (time d) :=
  ⟨h.second_symm hg hx,h.tangent_time hg hx,h.normal_time hg hx,h.metric_time hg hx,
    h.inverse_time hg hx,h.second_time hg hx,h.mean_time hg hx⟩

end Curvature.NormalEvolution
