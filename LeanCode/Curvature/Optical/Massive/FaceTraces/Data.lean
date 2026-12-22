import Curvature.Optical.Massive.Slice.Chart
import Curvature.Optical.Massive.EnergySpace.Components

/-!
# Energy input to the corrected inverse

A literal path on the closed interval has a specified value at
each time and a strong order-one representative in the bulk.
The real covectors have smooth classical slice values.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs Gradient)
open Slice (half)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

abbrev Z := Hs.realSpace (1/2) 2 X
abbrev H (W : Type*) [NormedAddCommGroup W] := L2Class 2 W
abbrev V (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] := Hs 1 2 W
abbrev Y (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] := Hs (1/2) 2 W
abbrev G (W : Type*) [NormedAddCommGroup W] := Gradient 2 W

def value := Hs.realPhysical (d := 2) (E := X) half.1.le

structure Data (s : ℝ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (B : ℝ) where
  p : Time s → H W
  continuous : Continuous p
  half : ∀ t, ∃ f : Y W, Hs.physical Slice.half.1.le f = p t ∧ ‖f‖ ≤ B
  one : Time s → V W
  mem : MemLp one 2 (intervalMeasure s)
  ae : ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (one t) = p t
  bound : eLpNorm one 2 (intervalMeasure s) ≤ ENNReal.ofReal B

structure CovectorData (s B : ℝ) where
  z : Time s → Z
  continuous : Continuous z
  smooth : ∀ t, ∃ f : X → X, ContDiff ℝ ∞ f ∧ ⇑(value (z t)) =ᵐ[volume] f
  half : ∀ t, ‖z t‖ ≤ B
  one : Time s → Hs.realSpace 1 2 X
  mem : MemLp one 2 (intervalMeasure s)
  ae : ∀ᵐ t ∂intervalMeasure s, Hs.realPhysical zero_le_one (one t) = value (z t)
  bound : eLpNorm one 2 (intervalMeasure s) ≤ ENNReal.ofReal B

end Curvature.Optical.Massive.FaceTraces
