import Curvature.Initial.Continuity.Image
import Curvature.Initial.EntireGraph
import Curvature.Initial.ForcedStrip.Data
import Curvature.Initial.Local.Ambient

/-!
# The closed strip and its joint inverse phase

Part 8, `st:initial-angular:setting` (S2). Each direction uses
one fixed orthonormal basis. The maps of the original Cartesian
variables take values in that same ambient vector space. Local
extensions are on open neighbourhoods and agree with the given
functions on the entire overlap with the closed strip.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label Φ)
open RicciCoordinates (Mat form)
open Continuity (box times Prefix)
open Sobolev (axis)

structure Phase where
  Q : Sphere → Mat 3
  orthogonal : ∀ w, (Q w)ᵀ * Q w = 1
  last : ∀ w, euclideanOperator (Q w) (axis 2) = w.val
  f : Sphere → Label → ℝ
  dt : Sphere → Label → ℝ
  pre : ∀ w, Prefix 2 (f w) (dt w)
  flat : ∀ w t, t ∈ Icc (-2:ℝ) (-1) → ∀ y, f w (t,y) = t
  local_f : ∀ w z, z ∈ box 2 → ∃ (O : Set Label) (v : Label → ℝ),
    IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ ∞ v O ∧ EqOn v (f w) (O ∩ box 2)
  u : Ambient × Sphere → ℝ
  inverse : ∀ w z, z ∈ box 2 → u (euclideanOperator (Q w) (Φ (f w) z),w) = z.1

namespace Phase

variable (F : Phase)

def X (w : Sphere) (z : Label) := euclideanOperator (F.Q w) (Φ (F.f w) z)
def S (w : Sphere) := F.X w '' box 2
def P (w : Sphere) (s : ℝ) := {x ∈ F.S w | F.u (x,w) = s}
def joint := {p : Ambient × Sphere | p.1 ∈ F.S p.2}
def inside (w : Sphere) := {x ∈ F.S w | F.u (x,w) ∈ Ioo (-2:ℝ) 2}
def interiorSet := {p : Ambient × Sphere | p.1 ∈ F.inside p.2}

def foot (w : Sphere) := EntireGraph.foot (F.Q w)
def labels (w : Sphere) (x : Ambient) : Label := (F.u (x,w),F.foot w x)

def du (w : Sphere) (x : Ambient) := fderivWithin ℝ (fun y => F.u (y,w)) (F.S w) x

def gradient (g : Field) (w : Sphere) (x : Ambient) : Ambient :=
  (form (g x)).inverse (F.du w x)

def a (g : Field) (w : Sphere) (x : Ambient) :=
  (Real.sqrt (form (g x) (F.gradient g w x) (F.gradient g w x)))⁻¹

def N (g : Field) (w : Sphere) (x : Ambient) := F.a g w x • F.gradient g w x

def drift (g : Field) (w : Sphere) (x : Ambient) :=
  F.dt w (F.labels w x) • w.val - F.a g w x • F.N g w x

end Phase

def collar (w : Sphere) := {x : Ambient | ⟪x,w.val⟫ ∈ Ioo (-2:ℝ) (-1)}

structure S2 (F : Phase) : Prop where
  open_interior : IsOpen F.interiorSet
  local_u : ∀ w x, x ∈ F.S w → ∃ (O : Set (Ambient × Ambient)) (v : Ambient × Ambient → ℝ),
    IsOpen O ∧ (x,w.val) ∈ O ∧ ContDiffOn ℝ ∞ v O ∧
    ∀ p ∈ F.joint, (p.1,p.2.val) ∈ O → F.u p = v (p.1,p.2.val)
  regular : ∀ w x, x ∈ F.S w → F.du w x ≠ 0

end Curvature.Initial.ForcedStrip
