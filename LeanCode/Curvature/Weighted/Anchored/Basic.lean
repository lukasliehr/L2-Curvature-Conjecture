import Curvature.Weighted.MetricGradients
import Curvature.Weighted.Classes
import Curvature.Analysis.MatrixEstimates

/-!
# Weighted harmonic coordinate corrections

For `st:fd204-1:anchored-correction`, order two always uses the
multi-index norm at weight −1/2. Gradient columns satisfy the curl
equation almost everywhere and the flux equation in compact tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Anchored

open Sobolev (axis)

abbrev MemA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : X → E) :=
  MemWeighted ⊤ 2 (-1/2) u

def size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : X → E) : ℝ :=
  (weightedNorm ⊤ 2 (-1/2) u).toReal

abbrev Test := 𝓓((⊤ : Region), ℝ)

def NoDiv (F : X → X) : Prop :=
  ∀ φ : Test, (∑ i : Fin 3, ∫ x, fderiv ℝ φ x (axis i) * F x i) = 0

def CurlFree (U : X → X) : Prop :=
  ∀ i j : Fin 3, ∀ᵐ x ∂volume, gradient ⊤ U x i j = gradient ⊤ U x j i

end Curvature.Weighted.Anchored
