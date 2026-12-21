import Curvature.DivCurl.Recovery.Restrict.Bounds
import Curvature.DivCurl.Recovery.AmbientCutoff

/-!
# Induction hypotheses for intrinsic recovery

For `st:a21-intrinsic-recovery:bounds`, the second norm starts at
one derivative of k. The fourth and sixth norms start with k itself.
The pointwise bounds stop strictly below the current order.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

universe u v
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

abbrev kJetLength (i : ℕ) := length h.spatial (h.k_smooth Initial.basis) i

/-- At stage n, the only second norm not already paired with a fourth
and sixth norm is the one at order n+1. -/
structure JetControl (n : ℕ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  two : ∀ i ≤ n, eLpNorm (h.kJetLength (i+1)) 2 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal L
  four : ∀ i ≤ n, eLpNorm (h.kJetLength i) 4 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal L
  six : ∀ i ≤ n, eLpNorm (h.kJetLength i) 6 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal L
  sup : ∀ i < n, ∀ p, h.kJetLength i p ≤ L

/-- The order m ambient derivative need only have a second norm. -/
structure AmbientControl (m : ℕ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  two : ∀ i ≤ m, eLpNorm (h.u i) 2 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal L
  four : ∀ i < m, eLpNorm (h.u i) 4 (h.spatial.spatialVolume b₀) ≤ ENNReal.ofReal L

end Curvature.DivCurl.MaximalVacuum
