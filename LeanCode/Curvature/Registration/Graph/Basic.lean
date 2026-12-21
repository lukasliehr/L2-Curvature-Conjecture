import Curvature.Registration.BallFlow
import Curvature.Einstein.Spacetime

/-!
# Registered graph domains and their bounds

Definition 32.8 (`st:registration:graph-domain`). The graph and the
bounds use the physical clock and the spatial part of the registration
field. The radii are separate data so that a continuation can keep the
same affine function while moving only the lower cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)
open Sobolev (axis)

local notation "Y₀" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)

def radius (R₀ Cb T s : ℝ) : ℝ := R₀ - Cb * (T-s)

structure Radius (R₀ Cb b T : ℝ) : Prop where
  initial : 0 < R₀
  speed : 0 < Cb
  lower : b ∈ Ico 0 T
  positive : 0 < radius R₀ Cb T b

/-- The version including the lower time is `ballDomain b T R`. -/
def graphDomain (b T : ℝ) (R : ℝ → ℝ) : Set Model :=
  {z | z.1 ∈ Ioc b T ∧ ‖z.2‖ < R z.1}

variable {M : Type*}

def spatial (Y : M → Einstein.X) (p : M) : X := Einstein.spacePart (Y p)

def coordinates (t : M → ℝ) (Y : M → Einstein.X) (p : M) : Model :=
  (t p,spatial Y p)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Timelike, future-directed time coordinate on the reference set.
The second inequality tests the direction against the future normal. -/
def FutureAxis (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀) (U : Set Y₀) : Prop :=
  ∀ y ∈ U, G y (axis 0) (axis 0) < 0 ∧ G y (N y) (axis 0) < 0

def pushedNormal (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (Y : M → Y₀) (p : M) : Y₀ :=
  mvfderiv I Y p (normal I g t p)

def tilt (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (Y : M → Y₀) (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀) (p : M) : ℝ :=
  -G (Y p) (pushedNormal I g t Y p) (N (Y p))

/-- The clock pairing is the future timelike cone on the physical slab. -/
structure R1At (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (Y : M → Y₀) (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀)
    (U : Set Y₀) (p : M) : Prop where
  mem : Y p ∈ U
  invertible : (mvfderiv I Y p).IsInvertible
  metric : ∀ v w, g p v w = G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p w)
  future : ∀ v : TangentSpace I p, Timelike g v ∧ 0 < mvfderiv I t p v →
    G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p v) < 0 ∧
    G (Y p) (N (Y p)) (mvfderiv I Y p v) < 0

structure R1 (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (Y : M → Y₀) (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀) (U : Set Y₀) (W : Set M) : Prop where
  openSet : IsOpen W
  atPoint : ∀ p ∈ W, R1At I g t Y G N U p

/-- The two inverse identities, also used on arbitrary open domains. -/
structure SectionOn (t : M → ℝ) (Y : M → Y₀) (ψ : Model → M) (η : Model → ℝ)
    (D : Set Model) : Prop where
  continuous : ContinuousOn ψ D
  height_continuous : ContinuousOn η D
  time : ∀ z ∈ D, t (ψ z) = z.1
  value : ∀ z ∈ D, Y (ψ z) = Einstein.point (η z) z.2

structure Graph (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (Y : M → Y₀) (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀) (U : Set Y₀)
    (b T : ℝ) (R : ℝ → ℝ) (ψ : Model → M) (η : Model → ℝ) : Prop
    extends SectionOn t Y ψ η (graphDomain b T R) where
  registration : ∃ W, R1 I g t Y G N U W ∧ MapsTo ψ (graphDomain b T R) W
  terminal : ∀ x : X, ‖x‖ < R T → η (T,x) = 0

structure Bounds (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (t : M → ℝ)
    (Y : M → Y₀) (G : Y₀ → Chart.Form Y₀) (N : Y₀ → Y₀)
    (Q : Set Y₀) (Γ C : ℝ) (ψ : Model → M) (D : Set Model) : Prop where
  one : 1 ≤ Γ
  positive : 0 < C
  lapse : ∀ z ∈ D, Curvature.lapse I g t (ψ z) ≤ 1
  tilt : ∀ z ∈ D, Registration.tilt I g t Y G N (ψ z) ≤ Γ
  speed : ∀ z ∈ D, ∀ v : TangentSpace I (ψ z), Causal.Future I g (normal I g t) (ψ z) v →
    ‖mvfderiv I (spatial Y) (ψ z) v‖ ≤ C * mvfderiv I t (ψ z) v
  image : MapsTo (Y ∘ ψ) D Q

variable {t : M → ℝ} {Y : M → Y₀} {ψ : Model → M} {η : Model → ℝ} {D : Set Model}

theorem SectionOn.left (h : SectionOn t Y ψ η D) (z : Model) (hz : z ∈ D) :
    coordinates t Y (ψ z) = z := by
  rw [coordinates,spatial,h.time z hz,h.value z hz,Einstein.spacePart_point]

theorem SectionOn.injective (h : SectionOn t Y ψ η D) : InjOn ψ D :=
  fun x hx y hy he => (h.left x hx).symm.trans ((congrArg (coordinates t Y) he).trans (h.left y hy))

end Curvature.Registration
