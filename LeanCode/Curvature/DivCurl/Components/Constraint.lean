import Curvature.DivCurl.Components.Manifold
import Curvature.DivCurl.Assembly.Trace
import Curvature.DivCurl.Current.Field

/-!
# The divergence constraint at two successive orders

In `lem:divcurl:spacetime` the pointwise condition `div k = 0` is proved
on the entire slice before differentiating it. Taking the derivative
prepends a slot and leaves the trace on precisely the next two slots.
-/

open Module Filter Set
open scoped Topology Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

local notation "I" => 𝓘(ℝ, E)

theorem ddk_trace_zero (b : Frame h.spatial p) :
    ∀ j l, ∑ i, h.ddkArray b j i i l = 0 :=
  h.derivative_trace_zero b (fun _ e l ↦ h.divergence_zero e l)

theorem currentVector_norm_le (p : M) :
    Real.sqrt (inducedField I J j g p (h.currentVector p) (h.currentVector p)) ≤
      h.kLength p * h.dkLength p := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  exact h.currentVector_length b

/-- Both the pointwise constraint and its derivative are now discharged. -/
theorem current_divergence_of_trace (b : Frame h.spatial p)
    (hW : ∀ i j l, h.ddkArray b i j i l - h.ddkArray b j i i l =
      -(∑ a, curvature h.spatial b i j a i * h.kBlock b a l) -
        ∑ a, curvature h.spatial b i j a l * h.kBlock b i a)
    (a : ℝ)
    (ha : a = ∑ i, ∑ j, ∑ l, (h.dkArray b i j l * h.dkArray b j i l +
      h.kBlock b j l * h.ddkArray b i j i l)) :
    h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      a + 5 / 8 * h.ambientLength p ^ 2 :=
  h.current_divergence_bound b hW (h.ddk_trace_zero b) a ha

end Curvature.DivCurl.MaximalVacuum
