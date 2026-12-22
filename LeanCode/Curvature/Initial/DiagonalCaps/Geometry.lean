import Curvature.Initial.Double
import Curvature.Initial.DiagonalCaps.Spectral
import Curvature.Initial.Bounds.Norms

/-!
# A global finite-regularity phase for cap pairs

Definition 62.7 (`st:initial-dd:caps`), (G1). The two regular
phases live in the same Cartesian metric on all of space. The
positive frequencies are arbitrary and do not enter the normals.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped Manifold ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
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

local notation "I" => 𝓘(ℝ,Ambient)
local notation "J" => ModelWithCorners.prod I (𝓡 2)

structure Geometry where
  R₀ : ℝ
  radius : 1 ≤ R₀
  g : Field
  u : Seed
  smooth_g : ContDiff ℝ 2 g
  positive : ∀ x, (g x).PosDef
  elliptic : ∀ x v : Ambient, (1/2:ℝ) * ‖v‖^2 ≤ form (g x) v v ∧ form (g x) v v ≤ 2 * ‖v‖^2
  smooth : ContMDiff J 𝓘(ℝ,ℝ) 4 u
  regular : ∀ w x, fderiv ℝ (fun y => u (y,w)) x ≠ 0
  flat : ∀ x, R₀ ≤ ‖x‖ → g x = 1
  affine : ∀ w x, R₀ ≤ ‖x‖ → u (x,w) = ⟪x,w.val⟫

namespace Geometry

variable (G : Geometry) (w : Sphere)

def metric : Double.Metric :=
  ⟨univ,G.g,isOpen_univ,G.smooth_g.contDiffOn,fun x _ => G.positive x⟩

abbrev volumeG := G.metric.volumeG

theorem volume_eq : G.volumeG = Continuity.dV G.g := by
  rw [volumeG,Double.Metric.volumeG,metric,Measure.restrict_univ]

theorem spatial : ContDiff ℝ 4 (fun x => G.u (x,w)) :=
  (G.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

def phase : Double.Phase G.metric where
  u x := G.u (x,w)
  regular := ((G.spatial w).of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).contDiffOn
  nonzero x hx := by
    intro he
    apply G.regular w x
    ext1 v
    rw [← G.metric.gradient_pair hx,he,map_zero,zero_apply]

abbrev a := (G.phase w).a
abbrev N := (G.phase w).N
abbrev theta := (G.phase w).theta
abbrev alpha := (G.phase w).alpha
abbrev logA := (G.phase w).logA
abbrev level := (G.phase w).level

def pair (z : Sphere) (l₁ l₂ : ℝ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) : Double.Data G.metric :=
  ⟨G.phase w,G.phase z,l₁,l₂,h₁,h₂⟩

def s (z : Sphere) (x : Ambient) := G.metric.dot x (G.N w x) (G.N z x)
def h (z : Sphere) (x : Ambient) := 1 - G.s w z x ^ 2

theorem pair_values (z : Sphere) (l₁ l₂ : ℝ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    (G.pair w z l₁ l₂ h₁ h₂).s = G.s w z ∧
    (G.pair w z l₁ l₂ h₁ h₂).h = G.h w z := ⟨rfl,rfl⟩

theorem a_pos (x : Ambient) : 0 < G.a w x := (G.phase w).a_pos (mem_univ x)
theorem unit (x : Ambient) : G.metric.dot x (G.N w x) (G.N w x) = 1 :=
  (G.phase w).unit (mem_univ x)

end Geometry
end Curvature.Initial.DiagonalCaps

namespace Curvature.Initial.DiagonalCaps

/-- The non-antipodality and angle bounds of (P3). -/
structure Pair.P3 {A : Caps} (D : Pair A) (G : Geometry) (c₀ c₁ c₂ : ℝ) : Prop where
  positive : 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂
  bounds : ∀ x, ∀ w ∈ D.left.cap, ∀ z ∈ D.right.cap, c₀ ≤ 1 + G.s w z x ∧
    c₁ * D.distance ^ 2 ≤ G.h w z x ∧ G.h w z x ≤ c₂ * D.distance ^ 2

end Curvature.Initial.DiagonalCaps
