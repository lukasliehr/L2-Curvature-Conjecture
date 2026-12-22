import Curvature.Initial.PacketInput.Estimates

/-!
# Signed scalar profiles on the geometric packet

The state of either signed phase lies in the profile domain.
The profile, including its assigned index, is chosen before
the metric, the phase and the input size.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketInput
open Angular (Sphere Space planeAt)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Bounds (GraphData Profile State)
open ScalarAssembly (Phase Comparison)
open DiagonalCaps (Geometry)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Matrix
open Optical.NormalData (plus minus)

/-- The index remains part of the choice even if the same function
is available with both indices. -/
structure Word where
  index : Fin 2
  value : State → ℝ
  profile : Profile index value

def Word.V (W : Word) (ε : ℝ) : ℝ := Bounds.V ε W.index

namespace Input
variable {P : Parameters} {ε : ℝ} (D : Input P ε) (σ : Sign) (w : Sphere) (x : Space)

theorem signed_lapse : D.prepared.a σ w x ∈ Icc (1/2:ℝ) (3/2) := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [(D.prepared.plus_fields w x).1]
    exact (D.pointwise w x).1
  rw [(D.prepared.minus_fields w x).1]
  exact (D.pointwise (-w) x).1

theorem signed_normal : ‖D.prepared.N σ w x‖ ≤ 2 := by
  have he : RicciCoordinates.form (D.g x) (D.prepared.N σ w x) (D.prepared.N σ w x) = 1 :=
    (D.prepared.phase σ w).unit (mem_univ x)
  have hl := (D.graph.comparable x (D.prepared.N σ w x)).1
  rw [he] at hl
  nlinarith

theorem state_mem : D.prepared.state σ (x,w) ∈ State.B := by
  rw [State.mem]
  refine ⟨⟨(norm_eq_of_mem_sphere w).le,?_⟩,D.signed_lapse σ w x,D.signed_normal σ w x⟩
  intro v
  change (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (D.g x) *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ (D.g x) *ᵥ v.ofLp ≤ 2 * ‖v‖^2
  rw [← Parabolic.Graph.form_dot]
  exact D.graph.comparable x v

end Input

namespace Word

variable (W : Word) {P : Parameters} {ε : ℝ}

def amplitude (D : Input P ε) (σ : Sign) (z : Space × Sphere) :=
  W.value (D.prepared.state σ z)

def background (w : Sphere) := W.value (State.flat w)

theorem exterior (D : Input P ε) (σ : Sign) {x : Space} (hx : 3/2 ≤ ‖x‖) (w : Sphere) :
    W.amplitude D σ (x,w) = W.background w := by
  rw [amplitude,D.prepared.state_exterior σ w hx,background]

theorem background_zero (h : W.index = 1) (w : Sphere) : W.background w = 0 :=
  W.profile.zero h w

theorem size (h : ε ∈ Ioc (0:ℝ) 1) : W.V ε ∈ Icc ε 1 := by
  unfold V Bounds.V
  generalize W.index = i
  fin_cases i <;> simp [h.2]

end Word

end Curvature.Initial.PacketInput
