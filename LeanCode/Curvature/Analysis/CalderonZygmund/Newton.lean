import Curvature.Analysis.CalderonZygmund.Newton.Identification
import Curvature.Analysis.CalderonZygmund.Newton.Isometry

/-!
# Newton potentials and Hessian multipliers

Part 3, Proposition 11.17 (`sc:cz:newton`). The convolution formula
holds everywhere for a compact smooth input. The L² statement
identifies the resulting classical Hessian with its exact multiplier
class. The unit norm for the full array uses all nine entries.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open Sobolev (HasWeakDeriv MultiIndex directional coordinateDirections)

theorem newton {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    LocallyIntegrable N volume ∧
    (∀ i, LocallyIntegrable (G i) volume ∧ HasWeakDeriv volume ⊤ [axis i] N (G i)) ∧
    ((∫ x, N x • laplacian f x) = -(∫ x, radialGradient f x) ∧
      (∫ x, N x • laplacian f x) = f 0) ∧
    ContDiff ℝ ∞ (potential f) ∧
    (∀ (a : MultiIndex 3) (x : X), directional (coordinateDirections a) (potential f) x =
      potential (directional (coordinateDirections a) f) x) ∧
    (∀ i, D i (potential f) = convolve (G i) f) ∧
    laplacian (potential f) = f ∧
    (∀ i j, ⇑(T i j (testClass hf hk)) =ᵐ[volume] D i (D j (potential f))) :=
  ⟨N_local,fun i => ⟨G_local i,weak_N i⟩,fundamental hf hk,potential_smooth hf hk,
    fun a x => (potential_directional hf hk (coordinateDirections a) x).2,
    fun i => funext fun x => (potential_gradient hf hk i x).2,
    funext (laplacian_potential hf hk),fun i j => T_represents i j hf hk⟩

theorem hessian_multipliers (f : L2) :
    (∀ i j, IsSelfAdjoint (T i j) ∧ ‖T i j f‖ ≤ ‖f‖) ∧
    eLpNorm (pack (fun i j => T i j f)) 2 volume = ‖f‖ₑ :=
  ⟨fun i j => ⟨selfAdjoint_T i j,norm_T i j f⟩,T_array_isometry f⟩

end Curvature.Elliptic.CZ
