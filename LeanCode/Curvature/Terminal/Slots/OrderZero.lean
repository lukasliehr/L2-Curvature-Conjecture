import Curvature.Terminal.Slots.Boundary.Equations

/-!
# Curvature slots at one vacuum point

Lemma `st:fd189-1:curvature-slots`. The chosen normal can have
either time orientation. No trace condition on the second form is
used. The Ricci assumption is imposed only at the evaluation point.
The same proof in a local open extension covers an ambient face.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open Harmonic (X)
open DivCurl (Frame frame_nonempty)
open DivCurl.MaximalVacuum (slotEmbedding slot_arguments)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

/-- A single list for each subset, independent of the ambient model. -/
def base (τ : Finset (Fin 4)) : Expression (4 - τ.card) 2 := (order_zero τ).choose

theorem base_value (τ : Finset (Fin 4)) {A R} (H : Equations A R)
    (u : Fin (4 - τ.card) → Spatial) :
    value A (base τ) u = read R (slotEmbedding τ u) :=
  (order_zero τ).choose_spec H u

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold S ∞ M] [IsManifold J ∞ N] {g : BilinearField J N}
    {j : M → N} {T : ∀ p : M, TangentSpace J (j p)} (h : Plaque g j T)

theorem curvature_slots (τ : Finset (Fin 4)) (p : M)
    (hv : ∀ u v, h.ambient.ricciValue (j p) u v = 0) :
    (base τ).value h.spatial (h.k_smooth b₀).coarea p = h.U 0 τ p := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  exact (identify _ _ b _ _ _ (base_value τ) (h.equations b hv)).symm

end Curvature.Terminal.Slots
