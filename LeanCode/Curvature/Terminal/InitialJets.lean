import Curvature.Terminal.InitialJets.Bound
import Curvature.Terminal.Slots

/-!
# Ambient jets on a complete maximal vacuum leaf

Proposition 126.13 (`st:a2-initial-jets:bound`). The constant sums
the costs of the universal expression lists before the manifold
and embedding are given. It uses no global L² norm of the second
form and works when the initial size vanishes.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialJets

open Harmonic (X)
open DivCurl (TimeOrientation MaximalVacuum)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
universe u

variable {B ν : ℝ} {m : ℕ}

def constant (m : ℕ) (B : ℝ) (hv : 0 < ν) :=
  max 1 (total Slots.slots m B hv)

theorem constant_pos (_hm : 1 ≤ m) (_hB : 0 ≤ B) (hv : 0 < ν) :
    0 < constant m B hv := zero_lt_one.trans_le (le_max_left _ _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace H Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]

theorem bound (hm : 1 ≤ m) (hB : 0 ≤ B) (hv : 0 < ν) (hc : h.spatial.LengthComplete)
    (hvol : ENNReal.ofReal ν ≤ volumeRadius h.spatial 1)
    (hlow : h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea 0 ≤ ENNReal.ofReal B)
    (hf : h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m < ⊤) :
    (∑ p ∈ Finset.range (m+1), h.WSize b₀ p 2) ≤ ENNReal.ofReal (constant m B hv) *
      h.spatial.intrinsicSize (h.k_smooth Initial.basis).coarea m :=
  (total_bound h hc hm hB hv hvol hlow hf Slots.slots (fun q τ => Slots.slots_value q τ h)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

end Curvature.Terminal.InitialJets
