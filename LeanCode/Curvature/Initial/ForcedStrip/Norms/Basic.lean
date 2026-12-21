import Curvature.Initial.ForcedStrip.Norms.Tensor
import Curvature.Initial.ForcedStrip.Geometry.Basic
import Curvature.Sobolev.VectorDistribution.Complex

/-!
# Norms on an incoming graph strip

Item (S4) of `st:initial-angular:setting`. Horizontal Sobolev
classes use planar Lebesgue measure at all real orders. Leaf
Lebesgue sizes use the induced area. Keep the two orders of
component summation and time integration distinct.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (dV times)
open Sobolev (Hs)
open Sobolev.VectorDistribution (complexInjection L1Loc)

abbrev Horizontal (ρ : ℝ) := Hs ρ 2 ℂ

def Represents {ρ : ℝ} (f : Plane → ℂ) (u : Horizontal ρ) : Prop :=
  ∃ h : LocallyIntegrable f volume, complexInjection ρ u = L1Loc.injection (L1Loc.ofFunction ℂ h)

open scoped Classical in
def size (ρ : ℝ) (f : Plane → ℂ) : ℝ≥0∞ :=
  if h : ∃ u : Horizontal ρ, Represents f u then ‖h.choose‖ₑ else ⊤

def timeMeasure : Measure ℝ := volume.restrict (times 2)

open scoped Classical in
def timeLp (p : ℝ≥0∞) (v : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if AEMeasurable v timeMeasure then eLpNorm v p timeMeasure else ⊤

def timeSup (v : ℝ → ℝ≥0∞) := ⨆ s ∈ times 2, v s

def intersection (a b : ℝ≥0∞) := a + b

def magnitude {r t : ℕ} (g : Field) (A : Ambient → AmbientTensor r t) (x : Ambient) :=
  length (g x) (A x)

def components {r t : ℕ} (A : Ambient → AmbientTensor r t) (I : Slot r t) (x : Ambient) :=
  A x I

def stripLp (F : Phase) (g : Field) (w : Sphere) (p : ℝ≥0∞) (f : Ambient → ℝ) :=
  eLpNorm f p ((dV g).restrict (F.S w))

def stripSup (F : Phase) (w : Sphere) (f : Ambient → ℝ) :=
  ⨆ x ∈ F.S w, ‖f x‖ₑ

def leafLp (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (q : ℝ≥0∞) (f : Ambient → ℝ) :=
  eLpNorm (F.pullScalar w f s) q (F.chartArea g w s)

def mixedLp (F : Phase) (g : Field) (w : Sphere) (p q : ℝ≥0∞) (f : Ambient → ℝ) :=
  timeLp p fun s => leafLp F g w s q f

def leafH (F : Phase) (w : Sphere) (s ρ : ℝ) (f : Ambient → ℝ) :=
  size ρ fun y => (F.pullScalar w f s y : ℂ)

def mixedH (F : Phase) (w : Sphere) (p : ℝ≥0∞) (ρ : ℝ) (f : Ambient → ℝ) :=
  timeLp p fun s => leafH F w s ρ f

def multiplier (F : Phase) (g : Field) (w : Sphere) (f df : Ambient → ℝ) :=
  stripSup F w f + timeSup (fun s => leafLp F g w s 2 df)

variable {ι : Type*} [Fintype ι]

def componentsH (F : Phase) (w : Sphere) (s ρ : ℝ) (u : ι → Ambient → ℝ) :=
  ∑ i, leafH F w s ρ (u i)

def mixedComponents (F : Phase) (w : Sphere) (p : ℝ≥0∞) (ρ : ℝ) (u : ι → Ambient → ℝ) :=
  timeLp p fun s => componentsH F w s ρ u

def horizontal (F : Phase) (w : Sphere) (p : ℝ≥0∞) (ρ : ℝ) (u : ι → Ambient → ℝ) :=
  ∑ i, mixedH F w p ρ (u i)

end Curvature.Initial.ForcedStrip.Norms
