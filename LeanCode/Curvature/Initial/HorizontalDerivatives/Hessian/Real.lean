import Curvature.Initial.HorizontalDerivatives.Hessian.Trace
import Curvature.Initial.HorizontalDerivatives.Connection
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Projected covariant derivative and Hessian

Use the smooth extension along the fixed vertical direction of
the actual graph gradient. Its tangential covariant derivative
has the required Hessian after lowering and projection.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.VectorTrace.Elliptic (frame_sq)
open Continuity (length)

def vector (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (φ : Ambient → ℝ)
    (x : Ambient) : Ambient :=
  F.push w s (F.foot w x)
    (Chart.scalarGradient (field (F.gamma g w s)) (F.pullScalar w φ s) (F.foot w x))

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

variable {φ : Ambient → ℝ} (hφ : Smooth F w s φ)
include h hφ

theorem scalar_gradient_smooth :
    ContDiff ℝ (∞:ℕ∞ω) (Chart.scalarGradient (field γ) (F.pullScalar w φ s)) :=
  contDiffOn_univ.mp ((leaf_metric h).smooth_scalarGradient (pull_smooth h.time hφ).contDiffOn)

theorem vector_smooth : ContDiff ℝ (∞:ℕ∞ω) (vector F g w s φ) :=
  ((push_smooth h).clm_apply (scalar_gradient_smooth h hφ)).comp (EntireGraph.foot_smooth _)

theorem vector_eq (y : Plane) :
    vector F g w s φ (φX y) = F.dP g w φ (φX y) := by
  rw [dP_eq h hφ,vector,F.foot_X]
  rfl

theorem hessian_pair (y u v : Plane) :
    F.leafHessian g w φ s y u v =
      form (g (φX y)) (F.vectorD g w (vector F g w s φ) (φX y) (P y u)) (P y v) := by
  have he (z : Plane) : vector F g w s φ (φX z) =
      P z (Chart.scalarGradient (field γ) (F.pullScalar w φ s) z) := by
    rw [vector,F.foot_X]
  have hc := covariant h (smooth_of_global (vector_smooth h hφ))
    (scalar_gradient_smooth h hφ) he y u v
  rw [(leaf_metric h).scalarGradient_deriv (f := F.pullScalar w φ s) (pull_smooth h.time hφ).contDiffOn (mem_univ y) u,
    ((leaf_metric h).invertible y (mem_univ y)).self_apply_inverse] at hc
  exact hc.symm

theorem hessian_eq (y : Plane) (u v : Ambient) :
    let x := φX y
    F.hessianP g w φ x u v =
      form (g x) (F.projection g w x (F.vectorD g w (vector F g w s φ) x (F.projection g w x u))) v := by
  have hz : (s,y) ∈ box 2 := ⟨h.time,trivial⟩
  dsimp only
  rw [Phase.hessianP,F.u_X w hz,F.foot_X,hessian_pair h hφ,F.projection_adjoint h.metric,
    push_foot h y _ (project_tangent h y _),push_foot h y _ (project_tangent h y _)]

theorem hessian_square (y : Plane) :
    F.hessianLength g w φ (φX y) ^ 2 ≤ F.vectorPLength g w (vector F g w s φ) (φX y) ^ 2 := by
  rw [Phase.hessianLength,Continuity.norm₂,Real.sq_sqrt (by positivity),← derivative_trace h y]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [hessian_eq h hφ y,frame_sq (h.metric _)]
  exact projection_square h y _

end Curvature.Initial.HorizontalDerivatives
