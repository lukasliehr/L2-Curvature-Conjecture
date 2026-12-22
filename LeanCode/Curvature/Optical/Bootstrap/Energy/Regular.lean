import Curvature.Optical.Bootstrap.Energy.Leaf
import Curvature.Optical.Hodge.Analysis.Energy

/-!
# Continuity of the gradient and its test adjoint in both parameters

For `st:fd112-2:frame` these estimates are local on the compact
support of a test. They do not use any global spacetime bound.
The connection coefficients are evaluated in the common frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace SlabField Slab Smooth frameGradient basis)
open Hodge (Components Gradient)
open Planar (Base strip)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t K : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s)
    (hγ : ∀ z ∈ strip s, (P.P z.1).g z.2 = H.γ z)
    (he : ∀ z ∈ strip s, P.e z.1 z.2 = H.e z.1 z.2)
    {r : ℕ}

local notation "V" => Hodge.Components ℝ r
local notation "W" => Hodge.Gradient ℝ r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def connection (i j k : Fin 2) (z : Base) :=
  (P.P z.1).g z.2 (frameGradient (P.P z.1) (P.e z.1) z.2 (P.e z.1 z.2 i) k) (P.e z.1 z.2 j)

theorem connection_smooth (i j k : Fin 2) :
    ContDiffOn ℝ ∞ (connection P i j k) (strip s) := by
  have hd := Slab.spatial (f := fun t x => P.e t x k) P.time.1 (P.smooth k)
  exact (P.metric.clm_apply ((hd.clm_apply (P.smooth i)).add
    ((P.christoffel.clm_apply (P.smooth i)).clm_apply (P.smooth k)))).clm_apply (P.smooth j)

def row (u : Base → V) (i : Fin 2) (z : Base) :=
  fderiv ℝ (fun x => u (z.1,x)) z.2 (P.e z.1 z.2 i) -
    Hodge.Components.action (fun j k => connection P i j k z) (u z)

theorem row_smooth {u : Base → V} (hu : ContDiffOn ℝ ∞ u (strip s)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (row P u i) (strip s) := by
  have hd := Slab.spatial (f := fun t x => u (t,x)) P.time.1 hu
  refine (hd.clm_apply (P.smooth i)).sub ?_
  refine (contDiffOn_piLp 2).mpr fun w => ?_
  simp only [Hodge.Components.action_apply]
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    (connection_smooth P _ _ _).smul ((contDiffOn_piLp 2).mp hu _)

def grad (u : Base → V) (z : Base) : W := WithLp.toLp 2 fun i => row P u i z

theorem grad_smooth {u : Base → V} (hu : ContDiffOn ℝ ∞ u (strip s)) :
    ContDiffOn ℝ ∞ (grad P u) (strip s) :=
  (contDiffOn_piLp 2).mpr (row_smooth P hu)

def adjoint (Z : Base → W) (z : Base) :=
  -∑ i, (row P (fun y => Z y i) i z - ∑ j, connection P i j i z • Z z j)

theorem adjoint_smooth {Z : Base → W} (hZ : ContDiffOn ℝ ∞ Z (strip s)) :
    ContDiffOn ℝ ∞ (adjoint P Z) (strip s) := by
  have hh (i : Fin 2) := (contDiffOn_piLp 2).mp hZ i
  exact (ContDiffOn.sum fun i _ => (row_smooth P (hh i) i).sub
    (ContDiffOn.sum fun j _ => (connection_smooth P _ _ _).smul (hh j))).neg

include hγ he

theorem row_eq (u : Base → V) (ht : t ∈ Icc 0 s) (x : X) (i : Fin 2) :
    row P u i (t,x) = H.conn ht (fun y => u (t,y)) x i :=
  derivative H P hγ he ht _ _ _

theorem grad_eq (u : Base → V) (ht : t ∈ Icc 0 s) (x : X) :
    grad P u (t,x) = H.grad ht (fun y => u (t,y)) x :=
  PiLp.ext fun i => row_eq H P hγ he u ht x i

theorem adjoint_eq (Z : Base → W) (ht : t ∈ Icc 0 s) (x : X) :
    adjoint P Z (t,x) = H.slabAdjoint Z (t,x) := by
  rw [H.slabAdjoint_eq Z (z := (t,x)) ht,H.negTrace_eq]
  have hc (i j k) : connection P i j k (t,x) = H.omega ht i j k x := omega H P hγ he ht _ _ _ _
  simp only [adjoint,row_eq H P hγ he _ ht,hc]

theorem slabAdjoint_continuous {Z : Base → W} (hZ : ContDiff ℝ ∞ Z) :
    ContinuousOn (H.slabAdjoint Z) (strip s) :=
  (adjoint_smooth P hZ.contDiffOn).continuousOn.congr fun z hz =>
    (adjoint_eq H P hγ he Z hz.1 z.2).symm

end Curvature.Optical.Bootstrap.Energy
