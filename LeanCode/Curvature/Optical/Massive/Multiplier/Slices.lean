import Curvature.Optical.Massive.Columns
import Curvature.Sharp.Resolution.Real

/-!
# Specified spatial classes and their Fourier sums

In `st:ff110-1:data` and `st:ff110-1:multiplier` the bulk
convention allows a null set of inadmissible times. Literal
suprema instead retain every given spatial class. In either
case the joint function is Lebesgue measurable.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X Cutoff)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E]

structure Admissible (q : Mode) (f : Time s × X → E)
    (u : Time s → L2Class 2 E) : Prop where
  joint : AEStronglyMeasurable f ((intervalMeasure s).prod volume)
  two : q = .two → ∀ᵐ t ∂intervalMeasure s, ⇑(u t) =ᵐ[volume] fun x => f (t,x)
  sup : q = .sup → ∀ t, ⇑(u t) =ᵐ[volume] fun x => f (t,x)

def realX [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : Cutoff)
    (q : Mode) (u : Time s → L2Class 2 E) :=
  Z q fun j t => ‖Sharp.realProject C j (u t)‖ₑ

def complexX [InnerProductSpace ℂ E] [CompleteSpace E] (C : Cutoff)
    (q : Mode) (u : Time s → L2Class 2 E) :=
  Z q fun j t => ‖Sharp.project C j (u t)‖ₑ

end Curvature.Optical.Massive
