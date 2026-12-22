import Curvature.Initial.PacketInput.Basic
import Curvature.Initial.CapTests

/-!
# Simultaneous geometric bounds for the scalar packet

Items (2) and (3) of `st:fd085-1:inputs`. The pointwise angular
norms use orthonormal slots in the tangent plane. The spatial H¹
norms transform the entire Cartesian array at fixed direction.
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

open CapArea (frame)
open DiagonalCaps (H1real)

/-- The unitary Cartesian H² norm, extended by infinity for
functions outside L². -/
def H2real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Space → E) : ℝ≥0∞ := by
  classical
  exact if h : MemLp F 2 volume then Bounds.HxReal 2 (h.toLp F) else ⊤

namespace Base
variable {P : Parameters} {ε : ℝ} (D : Base P ε) (w : Sphere) (x : Space)

def metricError : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => (D.g x - 1) i.1 i.2

def normalError := D.graph.N w x - w.val

def angularError : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  WithLp.toLp 2 fun i => AngularChain.d (fun z => D.normalError z x) w (frame w i.1) i.2

def angularLapse : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => AngularChain.d (fun z => D.graph.a z x) w (frame w i)

def hessianLength :=
  Bounds.length (frame w) (Bounds.jets (fun z => D.graph.N z x) 2 w)

def errors := H2real D.metricError + H2real (D.normalError w) +
  Bounds.sup (fun y => D.graph.a w y - 1) + Bounds.sup (D.normalError w) +
  Bounds.sup (D.angularError w) + H1real (D.angularError w) + H1real (D.angularLapse w)

theorem angularError_sq :
    ‖D.angularError w x‖^2 =
      ∑ i, ‖AngularChain.d (fun z => D.normalError z x) w (frame w i)‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,angularError]

theorem angularLapse_length : ‖D.angularLapse w x‖ = D.geometry.daLength w x := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  rfl

end Base

structure Input (P : Parameters) (ε : ℝ) extends Base P ε where
  g2 : toBase.geometry.G2 ε P.C
  g3 : toBase.geometry.G3 ε P.C
  g4 : toBase.geometry.G4 ε P.C
  g5 : toBase.geometry.G5 ε P.C
  g6 : toBase.geometry.G6 P.C
  estimates : ∀ w, toBase.errors w ≤ ENNReal.ofReal (P.C * ε)
  hessian : ∀ w x, toBase.hessianLength w x ≤ P.C

namespace Input
variable {P : Parameters} {ε : ℝ} (D : Input P ε)

/-- (G2) on the actual pointwise representatives of the graph data. -/
theorem pointwise (w : Sphere) (x : Space) :
    D.graph.a w x ∈ Icc (1/2:ℝ) (3/2) ∧ ‖D.angularLapse w x‖ ≤ P.C * ε ∧
      D.geometry.dNLength w x ≤ P.C := by
  rw [D.angularLapse_length]
  exact ⟨D.g2.lapse_bounds w x,D.g2.da_bound D.size.1.le P.pos.le w x,
    D.g2.dN_bound P.pos.le w x⟩

end Input

end Curvature.Initial.PacketInput
