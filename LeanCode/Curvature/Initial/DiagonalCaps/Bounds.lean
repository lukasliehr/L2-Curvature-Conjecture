import Curvature.Initial.DiagonalCaps.Area
import Curvature.Initial.AngularChain.Round
import Curvature.Initial.ForcedStrip.Low.Arrays

/-!
# Geometric and trace hypotheses for diagonal cap pairs

Definition 62.7, (G2)–(G6). Lebesgue norms of geometric quantities
use metric volume. The spatial H¹ norm uses the unitary Fourier
transform in Cartesian coordinates. Angular slots use the fixed
orthonormal basis at each direction.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form)
open FIO (Scalar)
open Differentiate (unit)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open CapArea (frame)
open Sobolev (axis)

def H1real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ambient → E) : ℝ≥0∞ := by
  classical
  exact if h : MemLp F 2 volume then Bounds.HxReal 1 (h.toLp F) else ⊤

def H1complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (F : Ambient → E) : ℝ≥0∞ := by
  classical
  exact if h : MemLp F 2 volume then Bounds.Hx 1 (h.toLp F) else ⊤

namespace Geometry

variable (G : Geometry) (w : Sphere) (x : Ambient)

def daLength := √(∑ i, (AngularChain.d (fun z => G.a z x) w (frame w i))^2)

def dNLength := √(∑ i, G.metric.length x (AngularChain.d (fun z => G.N z x) w (frame w i))^2)

def gradLength (f : Ambient → ℝ) (y : Ambient) := G.metric.length y (G.metric.grad f y)

def gradDLogLength :=
  √(∑ i, G.gradLength (fun y => AngularChain.d (fun z => G.logA z y) w (frame w i)) x ^ 2)

def nablaNLength :=
  √(∑ i, G.metric.length x (G.metric.nabla (G.N w) x (Continuity.frame (G.g x) i)) ^ 2)

def thetaLength := Continuity.norm₂ (G.g x) (fun u v => G.theta w x u v)

def nablaThetaLength := Continuity.norm₃ (G.g x) (Chart.formD G.metric.dot (G.theta w) x)

def dTheta : EuclideanSpace ℝ (Fin 2 × Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i =>
    AngularChain.d (fun z => G.theta z x (axis i.2.1) (axis i.2.2)) w (frame w i.1)

def traceSup {E : Type*} [NormedAddCommGroup E] (F : Ambient → E) :=
  ⨆ s, eLpNorm (fun y : G.level w s => F y.val) 2 (G.area w s)

theorem trace_empty {E : Type*} [NormedAddCommGroup E] (F : Ambient → E) (s : ℝ)
    (h : IsEmpty (G.level w s)) :
    eLpNorm (fun y : G.level w s => F y.val) 2 (G.area w s) = 0 := by
  rw [area,levelArea_empty h,eLpNorm_measure_zero]

structure G2 (ε C₁ : ℝ) : Prop where
  lapse : ∀ w, eLpNorm (fun x => G.a w x - 1) ⊤ G.volumeG ≤ 1/2
  angular_lapse : ∀ w, eLpNorm (G.daLength w) ⊤ G.volumeG ≤ ENNReal.ofReal (C₁ * ε)
  angular_normal : ∀ w, eLpNorm (G.dNLength w) ⊤ G.volumeG ≤ ENNReal.ofReal C₁

def G3 (ε C₁ : ℝ) : Prop :=
  ∀ w, eLpNorm ((G.phase w).realSize (G.logA w)) 2 G.volumeG +
    eLpNorm (G.nablaThetaLength w) 2 G.volumeG + eLpNorm (G.thetaLength w) 2 G.volumeG +
    H1real (G.dTheta w) ≤ ENNReal.ofReal (C₁ * ε)

def G4 (ε C₁ : ℝ) : Prop :=
  ∀ w, eLpNorm (G.gradLength (G.logA w)) 2 G.volumeG +
    eLpNorm (G.gradLength (G.logA w)) 4 G.volumeG + eLpNorm (G.thetaLength w) 4 G.volumeG +
    eLpNorm (G.gradDLogLength w) 2 G.volumeG + eLpNorm (G.nablaNLength w) 4 G.volumeG +
    eLpNorm (ForcedStrip.Low.symbolLength G.g) 4 G.volumeG ≤ ENNReal.ofReal (C₁ * ε)

def G5 (ε C₁ : ℝ) : Prop :=
  ∀ w, G.traceSup w (G.gradLength (G.logA w)) ≤ ENNReal.ofReal (C₁ * ε)

structure G6 (C : ℝ) : Prop where
  positive : 0 < C
  real : ∀ {ι : Type} [Fintype ι] (F : Ambient → EuclideanSpace ℝ ι),
    ContDiff ℝ 1 F → HasCompactSupport F →
      (⨆ w, G.traceSup w F) ≤ ENNReal.ofReal C * (eLpNorm F 2 volume) ^ (1/2:ℝ) *
        H1real F ^ (1/2:ℝ)
  complex : ∀ {ι : Type} [Fintype ι] (F : Ambient → EuclideanSpace ℂ ι),
    ContDiff ℝ 1 F → HasCompactSupport F →
      (⨆ w, G.traceSup w F) ≤ ENNReal.ofReal C * (eLpNorm F 2 volume) ^ (1/2:ℝ) *
        H1complex F ^ (1/2:ℝ)

end Geometry
end Curvature.Initial.DiagonalCaps
