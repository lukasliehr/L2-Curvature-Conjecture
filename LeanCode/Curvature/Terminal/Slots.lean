import Curvature.Terminal.Slots.Recurrence.Spatial

/-!
# Ambient curvature jet restrictions by intrinsic contractions

Lemma `init:slots`. For each order and each subset of the ordered
arguments, `slots` gives one list of contractions independent of the
choice of hypersurface. The argument works with every smooth unit
timelike normal and with boundary in the ambient vacuum manifold.
The specialized statement `slots_value` uses the notation of the
initial hierarchy on a maximal vacuum slice.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (TimeOrientation)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis


variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold S ∞ M] [IsManifold J ∞ N] {g : BilinearField J N}
    {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}

theorem slots_vacuum (q : ℕ) (τ : Finset (Fin (4+q)))
    (h : Plaque g j T) (hv : h.ambient.toSmoothMetric.Vacuum) :
    (slots q τ).value h.spatial (h.k_smooth b₀).coarea = h.U q τ :=
  h.slots_correct hv q τ

theorem slots_value (q : ℕ) (τ : Finset (Fin (4+q))) {o : TimeOrientation J g}
    (h : DivCurl.MaximalVacuum (E := X) g j T o) :
    (slots q τ).value h.spatial (h.k_smooth b₀).coarea = h.U q τ :=
  slots_vacuum q τ (Plaque.ofMaximal h) h.vacuum

end Curvature.Terminal.Slots
