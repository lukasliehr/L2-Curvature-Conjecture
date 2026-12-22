import Curvature.Sharp.ProductEnvelope
import Curvature.Sobolev.VectorDistribution
import Curvature.Sobolev.Duality
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Scalar control for weak curvature traces

For `st:a16-null-curvature:trace`, use the ordinary Fourier plane
at every time. Positive regularity refers to an a.e. representative
of the physical function, with a literal time quantifier at order ½.
For weak estimates we use the bilinear action on compact complex tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs)
open Sobolev.VectorDistribution (Test schwartz)

def Positive (a : ℝ) (f : X → ℝ) (B : ℝ) : Prop :=
  ∃ (ha : 0 ≤ a) (u : RealH a), ‖u‖ ≤ B ∧ ⇑(Hs.realPhysical ha u) =ᵐ[volume] f

structure Controlled (s : ℝ) (f : ℝ × X → ℝ) (B : ℝ) : Prop where
  half : ∀ t ∈ Icc 0 s, Positive (1/2) (fun y => f (t,y)) B
  bulk : ∃ M : ℝ → ℝ, (∀ t, 0 ≤ M t) ∧ MemLp M 2 (time s) ∧
    eLpNorm M 2 (time s) ≤ ENNReal.ofReal B ∧
      ∀ᵐ t ∂time s, Positive 1 (fun y => f (t,y)) (M t)

def test (f : X → ℝ) (φ : Test 2 ℂ) : ℂ := ∫ y, φ y * (f y : ℂ)

structure Weak (a : ℝ) (f : X → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  continuous : Continuous f
  bound : ∀ φ : Test 2 ℂ, ‖test f φ‖ ≤ B * ‖Hs.ofSchwartz (-a) (schwartz φ)‖

end Curvature.Optical.CutTrace
