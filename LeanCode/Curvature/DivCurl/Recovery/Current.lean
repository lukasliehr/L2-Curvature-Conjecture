import Curvature.DivCurl.Recovery.Current.Cutoff
import Curvature.DivCurl.Recovery.TensorCutoff

/-!
# Recovering the next spatial derivative

Step 3 of `st:a21-intrinsic-recovery:bounds`. Use the current with a
chosen input slot, then apply scalar absorption and the tensor Sobolev
estimate. No second norm of the next derivative is required in advance.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Harmonic (X)

def recoveryBound (n : ℕ) (r S N L : ℝ) : ℝ :=
  listBound 1 (S * Real.sqrt N) (1 + r⁻¹) L (cutoffCost n L)

theorem one_le_recoveryBound (n : ℕ) (r S N L : ℝ) :
    1 ≤ recoveryBound n r S N L :=
  one_le_listBound _ _ _ _ _

universe u k
local notation "I₀" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I₀ ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I₀ M} {hg : IsRiemannian I₀ g}
    {r S N : ℝ} {κ : Type k} {p : κ → M} {n : ℕ}
    {F : Tensor.Field X M 0 (n+1)} {d : M → ℝ} {L : ℝ}

local notation "dF" => Tensor.covariantDerivative Initial.basis hg.toSmoothMetric F

/-- Apply with `n = h + 2` and `s.val = h + 1` for the first original
slot of the second form after `h + 1` ordered derivative directions. -/
theorem recover (h : Sequence.ControlledCover.{u,0,0,k} hg r S N p)
    (c : hg.CutoffSequence) (s : Fin (n+1))
    (hF : Tensor.RegularOn Initial.basis ∞ F univ) (hL : 0 ≤ L)
    (hf : hg.tensorLp b₀ 2 univ F ≤ ENNReal.ofReal L)
    (hr : hg.tensorLp b₀ 2 univ (hg.jetTensor 0) ≤ ENNReal.ofReal L)
    (hd : Measurable (α := hg.spatialSpace b₀) d)
    (hd₂ : eLpNorm d 2 (hg.spatialVolume b₀) ≤ ENNReal.ofReal L)
    (hD : ∀ x (e : Frame hg x) I, |D s e.val (dF x) I| ≤ d x)
    (hH : ∀ x (e : Frame hg x) i j I, |H s e.val (dF x) i j I| ≤ d x) :
    let B := ENNReal.ofReal (recoveryBound n r S N L)
    hg.tensorLp b₀ 2 univ dF ≤ B ∧ hg.tensorLp b₀ 6 univ F ≤ B ∧ hg.tensorLp b₀ 4 univ F ≤ B :=
  single_cutoff h c hF hL hf (C := cutoffCost n L)
    (cutoff_tail hg s b₀ (by simp [Harmonic.X]) hF hL hf hr hd hd₂ hD hH c)

end Curvature.DivCurl.Recovery.Current
