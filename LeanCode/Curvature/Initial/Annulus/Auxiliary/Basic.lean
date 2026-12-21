import Curvature.Initial.Continuity.Data
import Curvature.Initial.Annulus.Input

/-!
# The scalar and momentum defects

Lemma 46.3, `st:initial-defects:aux`. The Cartesian momentum array
contains the components of a covector, so its covariant derivative
includes a connection correction in the second slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Annulus
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field)
open Continuity (frame norm₂)
open Extension.Classical (scalarCurvature normKsq)
open Extension.Radial (partial₁)

def shell : Set Ambient := {x | 3/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

variable (g k : Field)

def E (x : Ambient) : ℝ := scalarCurvature partial₁ g x - normKsq g k x

def J : Ambient → Ambient := Extension.Classical.divergence partial₁ g k

def dELength (x : Ambient) := √(∑ i, (fderiv ℝ (E g k) x (frame (g x) i))^2)

def jLength (x : Ambient) := √(∑ i, ⟪J g k x,frame (g x) i⟫^2)

def covJ (x u v : Ambient) :=
  ⟪fderiv ℝ (J g k) x u,v⟫ - ⟪J g k x,Chart.christoffel (field g) x u v⟫

def covJLength (x : Ambient) := norm₂ (g x) (covJ g k x)

def defectLength (x : Ambient) :=
  |E g k x| + dELength g k x + jLength g k x + covJLength g k x

def cartesianNorm :=
  Weighted.unweightedNorm ⊤ 2 (fun x => g x - 1) + Weighted.unweightedNorm ⊤ 1 k

def annularNorm (m : ℕ) := cNorm shell m (fun x => g x - 1) + cNorm shell m k

def defectNorm := cNorm univ 1 (E g k) + cNorm univ 1 (J g k)

end Curvature.Initial.Annulus
