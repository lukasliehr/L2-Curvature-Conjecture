import Curvature.Optical.Slab.Product
import Curvature.Optical.NormalData.Symbol

/-!
# Signed phases on closed and half-open prefixes

Definition 29.21 (`st:fd031-1:normal-data`). The time derivative
uses the actual interval at each attained end. Both formulations
of the equation apply also when the spatial differential vanishes.
-/

open Filter Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)

def slice (u : Family) (t : ℝ) : Seed := fun z => u (t,z)

def momentum (u : Family) (t : ℝ) (x : Space) (w : Sphere) :=
  column (Dx (slice u t) w x)

def Ψ (u : Family) (t : ℝ) (w : Sphere) := phaseMap (slice u t) w

def Φ (a : Seed) (σ : Sign) (w : Sphere) := phaseMap (signed a σ) w

variable {B : NormalBounds} (D : NormalData B)

def grad (u : Family) (t : ℝ) (x : Space) (w : Sphere) :=
  D.raise t x (momentum u t x w)

def Tu (I : Set ℝ) (u : Family) (t : ℝ) (x : Space) (w : Sphere) :=
  (D.n (t,x))⁻¹ * derivWithin (fun s => u (s,x,w)) I t

def Equation (σ : Sign) (I : Set ℝ) (u : Family) : Prop :=
  ∀ t ∈ I, ∀ x w, HasDerivWithinAt (fun s => u (s,x,w))
    (D.H σ t x (momentum u t x w)) I t

def NormalEquation (σ : Sign) (I : Set ℝ) (u : Family) : Prop :=
  ∀ t ∈ I, ∀ x w, D.Tu I u t x w = -σ.val * D.length t x (D.grad u t x w)

structure Phase (σ : Sign) (I : Set ℝ) (u : Family) : Prop where
  window : Window B.L I
  smooth : Slab.SmoothParam Model I u
  initial : slice u 0 = signed D.a σ
  equation : D.Equation σ I u

variable {I : Set ℝ} {u : Family} {σ : Sign}

theorem time_derivative (hu : Slab.SmoothParam Model I u)
    {t : ℝ} (ht : t ∈ I) (x : Space) (w : Sphere) :
    HasDerivWithinAt (fun s => u (s,x,w)) (derivWithin (fun s => u (s,x,w)) I t) I t := by
  exact ((hu.time_prod x w).differentiableOn (by simp) _ ht).hasDerivWithinAt

theorem slice_smooth (hu : Slab.SmoothParam Model I u) {t : ℝ} (ht : t ∈ I) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (slice u t) := by
  exact hu.spatial_prod ht

theorem equation_iff (σ : Sign) (hI : Window B.L I) (hu : Slab.SmoothParam Model I u) :
    D.Equation σ I u ↔ D.NormalEquation σ I u := by
  constructor
  · intro h t ht x w
    exact (D.equation_pointwise σ (hI.subset ht) x (momentum u t x w) _).mp
      ((h t ht x w).derivWithin (hI.unique t ht))
  · intro h t ht x w
    have hh := time_derivative hu ht x w
    rw [(D.equation_pointwise σ (hI.subset ht) x (momentum u t x w) _).mpr (h t ht x w)] at hh
    exact hh

theorem phase_iff_normal :
    D.Phase σ I u ↔ Window B.L I ∧ Slab.SmoothParam Model I u ∧
      slice u 0 = signed D.a σ ∧ D.NormalEquation σ I u := by
  constructor
  · intro h
    exact ⟨h.window,h.smooth,h.initial,(D.equation_iff σ h.window h.smooth).mp h.equation⟩
  · rintro ⟨hi,hs,ha,he⟩
    exact ⟨hi,hs,ha,(D.equation_iff σ hi hs).mpr he⟩

theorem gradient_dual (hI : Window B.L I) {t : ℝ} (ht : t ∈ I) (u : Family)
    (w : Sphere) (x v : Space) :
    bilinear (D.g (t,x)) v (D.grad u t x w) = Dx (slice u t) w x v :=
  D.duality (hI.subset ht) x _ v

theorem Phase.initial_chart {D : NormalData B} (h : D.Phase σ I u) (w : Sphere) :
    Ψ u 0 w = Φ D.a σ w := by rw [Ψ,Φ,h.initial]

end Curvature.Optical.NormalData
