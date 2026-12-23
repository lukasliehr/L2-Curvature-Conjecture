import Curvature.Optical.InitialCap.Fields

/-!
# Angular fields of the physical normal on a cap

The fields `A₀`, `B₀`, `C₀`, `H₀` shared by Lemma `st:fd062-3:cap-defects`, Theorem
`st:a19-angular-cap:traces`, Definition `st:fb093-1:angular-prefix` and Lemma
`st:fd152-1:cap-angular`. Angular derivatives are taken at a fixed Cartesian point, with the
round connection in the angular slots and a flat target. `A₀ = d_ω N₀` is `Slice.W`. Hilbert
lengths use the physical metric in spatial slots and the round metric in angular slots.
None of these fields depends on the lapse of the slice.
-/

open MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal ContDiff Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Ambient)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open CapArea (frame)

set_option backward.isDefEq.respectTransparency false

namespace Slice
variable (C : Slice) (w : Sphere) (x : Ambient)

/-- `B₀ = ∇^σ d_ω N₀`. -/
def normalHessian (e f : planeAt w) : Ambient := AngularChain.H (fun z => C.N z x) w e f

/-- `C₀ = Π₀ ∇^σ d_ω N₀`. -/
def angularDefect (e f : planeAt w) : Ambient := C.proj w x (C.normalHessian w x e f)

/-- `H₀ = A₀^* g₀ A₀ - σ`. -/
def gramDefect (e f : planeAt w) : ℝ := (C.phys w).dot x (C.W w x e) (C.W w x f) - ⟪e,f⟫

/-- The Hilbert length of `C₀`. -/
def angularLength : ℝ :=
  √(∑ i, ∑ j, (C.phys w).length x (C.angularDefect w x (frame w i) (frame w j)) ^ 2)

/-- The Hilbert length of `H₀`. -/
def gramLength : ℝ := √(∑ i, ∑ j, C.gramDefect w x (frame w i) (frame w j) ^ 2)

/-- The Hilbert length of `d_P d_ω b₀`, by the tangential gradients of the components. -/
def lapseLength : ℝ :=
  √(∑ i, (C.phys w).length x
    (C.proj w x ((C.phys w).grad (fun y => delta C.b w y (frame w i)) x)) ^ 2)

end Slice

namespace Section
variable {C : Slice} {w : Sphere} {v : ℝ}

/-- The `L²` norm of a scalar over the part of a section in `K`, in the physical area. -/
def two (S : Section C.u w v) (F : Ambient → ℝ) (K : Set Ambient) : ℝ≥0∞ :=
  eLpNorm F 2 ((S.area C.g).restrict K)

end Section

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The slice of a prepared input with unit lapse, for fields that do not use the lapse. -/
def seedSlice (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : StripSelection.Frame) : Slice :=
  slice P D hs B (n := fun _ => 1) contDiff_const (fun _ => one_pos)

/-- The angular fields of the slice with any lapse are those of the slice with unit lapse. -/
theorem seedSlice_fields (P : Choices p) (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
    (B : StripSelection.Frame) {n : Ambient → ℝ} (hn : ContDiff ℝ ∞ n) (hp : ∀ x, 0 < n x) :
    (slice P D hs B hn hp).b = (seedSlice P D hs B).b ∧
    (slice P D hs B hn hp).N = (seedSlice P D hs B).N ∧
    (slice P D hs B hn hp).proj = (seedSlice P D hs B).proj ∧
    (slice P D hs B hn hp).angularLength = (seedSlice P D hs B).angularLength ∧
    (slice P D hs B hn hp).gramLength = (seedSlice P D hs B).gramLength ∧
    (slice P D hs B hn hp).lapseLength = (seedSlice P D hs B).lapseLength :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Curvature.Optical.InitialCap
