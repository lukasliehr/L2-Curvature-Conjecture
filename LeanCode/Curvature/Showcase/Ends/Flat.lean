import Curvature.Showcase.Ends.Atlas
import Curvature.Showcase.Ends.Family

/-!
# Asymptotically flat slices and end atlases

For a spacetime over `[0,T]` with the fields `n`, `γ`, `κ` in the labels, the slices are
asymptotically flat, continuously in time near every time, if and only if near every time there is a
weighted continuous end atlas over a relatively open window. The showcase uses compact intervals of
times and the library relatively open ones, so one passes to the interior of the interval, and from
the window to a smaller compact interval. The clock only has to be `C¹`.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S] [T2Space S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

set_option linter.unusedVariables false in
/-- The slices are asymptotically flat in the sense of the showcase, continuously in time near every
time, if and only if the spacetime is admissible in the sense of the library: every time has a
relatively open window with a weighted continuous end atlas. The hypothesis `0 < T` belongs to the
common interface of the comparison and is not used. -/
theorem Represents.flat_iff (R : Represents h P T n γ κ) (hT : 0 < T) :
    (∀ s ∈ Icc 0 T, ∃ ε > 0,
      FlatFamily (Icc 0 T ∩ Icc (s - ε) (s + ε)) (fun s => (γ s).inner) κ) ↔
      ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
        ∃ A : h.EndAtlas U.carrier, A.WeightedContinuous :=
  ⟨R.endAtlas_of_flat,R.flat_of_endAtlas⟩

end Curvature.Showcase
