import Curvature.Optical.InitialCap.Expansion.Covariant

/-!
# The sums of norms on a section

The quantities in Lemma `st:fd096-3:expansion`. The pointwise sums use square sums over a round
orthonormal frame. The norms on a section use its induced metric in graph coordinates, given as
a plane with comparable metric. Intersections and names are added.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Sharp (X)
open Heat (Profiles)
open Heat.Plane (Comparable)
open CapArea (frame)
open CutTrace (listSize size)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The physical fields on the initial slice in all directions, extended by projection. Here `M` is
the mass aspect and `H` the ingoing derivative of the null lapse at the boundary. -/
@[ext] structure Arrays where
  g : Field
  k : Field
  n : Ambient → ℝ
  b : Sphere → Ambient → ℝ
  N : Sphere → Ambient → Ambient
  proj : Sphere → Ambient → Ambient →L[ℝ] Ambient
  chi : Sphere → Ambient → Chart.Form Ambient
  kP : Sphere → Ambient → Chart.Form Ambient
  tau : Sphere → Ambient → ℝ
  kappa : Sphere → Ambient → Ambient →L[ℝ] ℝ
  kappaBar : Sphere → Ambient → Ambient →L[ℝ] ℝ
  zeta : Sphere → Ambient → Ambient →L[ℝ] ℝ
  dlogb : Sphere → Ambient → Ambient →L[ℝ] ℝ
  d : Sphere → Ambient → ℝ
  nu : Sphere → Ambient → ℝ
  M : Sphere → Ambient → ℝ
  H : Sphere → Ambient → ℝ

/-- The fields of Definition `st:fd096-3:fields` with the spatial formulas for `M` and `H`. -/
abbrev Slice.arrays (C : Slice) : Arrays where
  g := C.g
  k := C.k
  n := C.n
  b := C.b
  N := C.N
  proj := C.proj
  chi := C.chi
  kP := C.kP
  tau := C.tau
  kappa := C.kappa
  kappaBar := C.kappaBar
  zeta := C.zeta
  dlogb := C.dlogb
  d := C.d
  nu := C.nu
  M := C.M
  H := C.H

namespace Arrays
variable (R : Arrays) (w : Sphere) (x : Ambient)

/-- The derivative of a spatial scalar along the normal. -/
def normal (f : Ambient → ℝ) : ℝ := fderiv ℝ f x (R.N w x)

/-- The differential of a spatial scalar along the section, extended by projection. -/
def dP (f : Ambient → ℝ) : Ambient →L[ℝ] ℝ := (fderiv ℝ f x).comp (R.proj w x)

/-- The angular derivative of the normal at a fixed point. -/
def W (e : planeAt w) : Ambient := delta R.N w x e

/-- The round covariant second derivative of the normal at a fixed point. -/
def normalHessian (e f : planeAt w) : Ambient := AngularChain.H (fun z => R.N z x) w e f

/-- The sum `|b-1| + |d_ω b| + |τ| + |N+ω|` with the round square sum. -/
def firstDefect : ℝ :=
  |R.b w x - 1| + √(∑ a, delta R.b w x (frame w a) ^ 2) + |R.tau w x| + ‖R.N w x + w.val‖

/-- The sum `|d_ω N| + |∇^σ d_ω N|` with the round square sums. -/
def normalJet : ℝ :=
  √(∑ a, ‖R.W w x (frame w a)‖ ^ 2) +
    √(∑ a, ∑ c, ‖R.normalHessian w x (frame w a) (frame w c)‖ ^ 2)

end Arrays

/-- The sum of the interpolation norm of order one half and of the area norms of exponents two
and four. -/
def fieldNorm {K : ℝ} (P : Comparable K) {q : ℕ} (G : Bootstrap.Field q) : ℝ≥0∞ :=
  Planar.fractional (Root.leaf P) (1/2) G + (areaNorm P 2 G + areaNorm P 4 G)

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v) (R : Arrays) {K : ℝ}
  (P : Comparable K) (p : Profiles)

/-- The rotation coefficients `γ(∇_i e₁,e₂)` and the distances of the metric and of the frame
from the identity with their first derivatives. -/
def graphNorm : ℝ≥0∞ :=
  eLpNorm (fun y => S.gamma R.g y - 1) ⊤ volume + eLpNorm (fun y => S.E R.g y - 1) ⊤ volume +
    eLpNorm (classicalGradient (S.gamma R.g)) 2 volume +
    eLpNorm (classicalGradient (S.E R.g)) 2 volume +
    listSize (1/2) (fun i y => (Root.plane P).Γ y i)

/-- The sum over the eight fields of the list. -/
def listNorm : ℝ≥0∞ :=
  fieldNorm P (S.bilinear (R.chi w)) + fieldNorm P (S.bilinear (R.kP w)) +
    fieldNorm P (S.covector (R.kappa w)) + fieldNorm P (S.covector (R.zeta w)) +
    fieldNorm P (S.scalar (R.d w)) + fieldNorm P (S.scalar (R.nu w)) +
    fieldNorm P (S.covector (R.dlogb w)) + fieldNorm P (S.covector (R.kappaBar w))

/-- The orthonormal frame `(e₁,e₂,N)` along the section. -/
def adapted (a : Fin 3) (y : Plane) : Ambient :=
  ![S.tangent R.g 0 y,S.tangent R.g 1 y,R.N w (S.X y)] a

/-- The nine entries of the second form in the adapted frame. -/
def entries (a : Fin 3 × Fin 3) (y : Plane) : ℝ :=
  field R.k (S.X y) (S.adapted R a.1 y) (S.adapted R a.2 y)

/-- The remaining sum over the entries of the second form, the trace and its derivatives, the
mass aspect and the normal derivative of the lapse. -/
def massNorm : ℝ≥0∞ :=
  listSize (1/2) (S.entries R) + size (1/2) (fun y => R.n (S.X y) * R.d w (S.X y)) +
    (⨆ y, ENNReal.ofReal |R.tau w (S.X y)|) +
    Planar.fractional (Root.leaf P) (1/8) (S.scalar fun x => R.normal w x (R.tau w)) +
    heatBlocks p (Root.leaf P) (S.covector fun x => R.dP w x (R.tau w)) +
    heatBlocks p (Root.leaf P) (S.scalar (R.M w)) +
    (areaNorm P 2 (S.scalar fun x => R.normal w x (R.b w)) +
      areaNorm P 4 (S.scalar fun x => R.normal w x (R.b w))) +
    areaNorm P 2 (S.scalar (R.H w)) +
    areaNorm P 4 (S.scalar fun x => R.H w x - R.b w x * R.nu w x)

/-- The sum for one round unit direction. The angular derivatives of the projected arrays are
taken at a fixed Cartesian point and then projected. -/
def angularNorm (e : planeAt w) : ℝ≥0∞ :=
  Planar.fractional (Root.leaf P) (1/2)
      (S.bilinear fun x => pull (delta R.chi w x e) (R.proj w x)) +
    areaNorm P 2 (S.covector fun x => (delta R.zeta w x e).comp (R.proj w x)) +
    areaNorm P 2 (S.covector fun x => R.dP w x fun z => delta R.b w z e) +
    areaNorm P 2 (S.covariant P R.g fun x => R.W w x e)

variable {P R}

/-- The plane of a section carries the frame of its graph coordinates. -/
theorem root_matrix {g : Field} (h : ∀ y, P.matrix y = S.gamma g y) (y : Plane) :
    Root.matrix P y = S.E g y := by
  rw [Root.matrix_eq,h]
  rfl

theorem graph_coordinate (h : ∀ y, P.matrix y = S.gamma R.g y) :
    S.graphNorm R P = Root.coordinate P := by
  have h₁ : P.matrix = S.gamma R.g := funext h
  have h₂ : (Root.plane P).frame = S.E R.g := funext fun y =>
    (Root.transition P y).trans (S.root_matrix h y)
  have h₃ : (Root.plane P).matrix = S.gamma R.g := h₁
  rw [Root.coordinate,Massive.Plane.deviation,h₂,h₃,h₁]
  rfl

end Section
end Curvature.Optical.InitialCap
