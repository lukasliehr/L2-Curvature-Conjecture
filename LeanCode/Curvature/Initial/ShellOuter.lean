import Curvature.Initial.ShellOuter.Phase
import Curvature.Initial.ShellOuter.Bounds

/-!
# Simultaneous exterior control in the two normalized metrics

For `st:fd089-2:selected-graphs`, the shell hypotheses on one phase
give a common constant in the auxiliary and physical metrics. Both
results use the given global regular fields and their actual levels.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold ENNReal
noncomputable section

namespace Curvature.Initial.ShellOuter
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (Frame frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (Phase Chosen Result actual V F band region)
open Sobolev (directional classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D C η : ℝ}
    {g k : Field} {u : Seed} {w : Sphere}

theorem both (hd : 1 ≤ D) (d : CutoffInput p) (hs : d.d.η.toReal ∈ Ioc (0:ℝ) 1)
    (h : Phase D d.d.η.toReal u) (r : Bounds.Regular d.g u) (R : Bounds.Regular d.h u) :
    Control r d.k (constant p D) d.d.η.toReal ∧ Control R d.l (constant p D) d.d.η.toReal :=
  ⟨control hd d hs h r (.inr ⟨rfl,rfl⟩),control hd d hs h R (.inl ⟨rfl,rfl⟩)⟩

end Curvature.Initial.ShellOuter
