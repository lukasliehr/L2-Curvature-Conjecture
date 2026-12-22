import Curvature.Optical.CutTrace.Weak
import Curvature.Optical.CutSlots.Signed
import Curvature.Optical.Hodge.Codazzi
import Curvature.Optical.Hodge.Setting
import Curvature.Optical.Planar.Energy

/-!
# The hypotheses and norms of the weak curvature trace

In `st:a16-null-curvature:trace` the transported Hodge chart and
the planar geometry are the same on the entire cylinder. Every
Sobolev size below is that of the classical slice distribution, with
value infinity outside the indicated space. Lists carry square sums.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis SlabField)
open Sobolev (Hs)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η : ℝ} (H : Hodge.Setting s E M) (P : Planar.Geometry K s)

abbrev Base := ℝ × X
abbrev Pair := Fin 2

def coefficient (i j : Pair) (z : Base) : ℝ := H.γ z (basis i) (H.e z.1 z.2 j)
def entry (i j : Pair) (z : Base) : ℝ := H.e z.1 z.2 i j

def first (F : SlabField 0 1) (i : Pair) (z : Base) : ℝ :=
  oneFormEquiv X (F z) (H.e z.1 z.2 i)

def second (F : SlabField 0 2) (i j : Pair) (z : Base) : ℝ :=
  bilinear (F z) (H.e z.1 z.2 i) (H.e z.1 z.2 j)

def frameDerivative (t : ℝ) (x : X) : ℝ :=
  √(∑ i, ∑ j, ‖fderiv ℝ (fun y => entry H i j (t,y)) x‖ ^ 2)

def rotation (i : Pair) (z : Base) := H.Γ z (basis i)
def gauss (z : Base) := H.gauss (H.e z.1 z.2) z
def weightedGauss (z : Base) := H.J z * gauss H z

def areaSlab := (slab s).withDensity fun z => ENNReal.ofReal (H.J z)

def listSize {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → X → ℝ) : ℝ≥0∞ :=
  (∑ i, size a (f i) ^ 2) ^ (1/2:ℝ)

def gammaInitial := listSize (1/2) (fun i y => rotation H i (0,y))

open scoped Classical in
def sigma (z : Base) : ℝ :=
  if hz : z ∈ ClosedData.cylinder 0 s X then
    letI := tangent_finite 𝓘(ℝ,E) (H.Φ z).2
    let S := H.d.screen (H.Φ z) (H.mem hz)
    Contraction.scalar S (Bel.leftDual S.flat (H.o.fibre (H.Φ z)) (H.d.cutCurvature (H.Φ z)))
  else 0

def betaBar (i : Pair) (z : Base) : ℝ :=
  (1/2) * Bel.value (H.curvature z) (H.columns z (H.e z.1 z.2 i))
    (H.incoming z) (H.incoming z) (H.outgoing z)

def signal (z : Base) : Fin 6 → ℝ :=
  ![H.ρ z,sigma H z,first H H.β 0 z,first H H.β 1 z,betaBar H 0 z,betaBar H 1 z]

def signalSize (t : ℝ) := listSize (-(1/2)) (fun i x => signal H (t,x) i)

structure Assumptions (η : ℝ) : Prop where
  eta : η ∈ Icc (0:ℝ) 1
  metric : ∀ z ∈ ClosedData.cylinder 0 s X, (P.P z.1).g z.2 = H.γ z
  connection : ∀ z ∈ ClosedData.cylinder 0 s X, P.B z = H.A z
  frame : ∀ z ∈ ClosedData.cylinder 0 s X, P.e z.1 z.2 = H.e z.1 z.2
  coordinates : P.Coordinates
  lapse : ∀ z ∈ ClosedData.cylinder 0 s X, H.n z ≤ K
  de : ∀ t ∈ Icc 0 s, eLpNorm (frameDerivative H t) 2 volume ≤ ENNReal.ofReal K
  torsion : P.energy H.zeta + P.energy H.kappaBar ≤ ENNReal.ofReal (K*η)
  main : P.energy H.χ + P.energy H.kP + P.energy H.kappa + gammaInitial H +
    eLpNorm H.ρ 2 (areaSlab H) ≤ ENNReal.ofReal (K*η)

structure Conclusion (B : ℝ) : Prop where
  signal_finite : ∀ t ∈ Icc 0 s, ∀ i, size (-(1/2)) (fun x => signal H (t,x) i) < ⊤
  gauss_finite : ∀ t ∈ Icc 0 s, size (-(1/2)) (fun x => gauss H (t,x)) < ⊤
  weighted_finite : ∀ t ∈ Icc 0 s, size (-(1/2)) (fun x => weightedGauss H (t,x)) < ⊤
  estimate : (⨆ t ∈ Icc 0 s, signalSize H t) + eLpNorm (gauss H) 2 (areaSlab H) +
    (⨆ t ∈ Icc 0 s, (size (-(1/2)) (fun x => gauss H (t,x)) +
      size (-(1/2)) (fun x => weightedGauss H (t,x)))) ≤ ENNReal.ofReal B

end Curvature.Optical.CutTrace
