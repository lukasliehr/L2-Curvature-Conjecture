import Curvature.Optical.CutTrace.Setting

/-!
# Signed cut identities in the transported basis

Component expressions for `st:a16-null-curvature:trace`. All derivatives
are taken on the metric of the given plane, including those in the
differentiated trace. The frame and the coordinates have the same
positive orientation.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M)

def gradOne (F : SlabField 0 1) (ht : t ∈ Icc 0 s) (i j : Pair) (x : X) :=
  oneFormEquiv X (H.spatial F ht x (H.e t x i)) (H.e t x j)

def gradTwo (F : SlabField 0 2) (ht : t ∈ Icc 0 s) (i j k : Pair) (x : X) :=
  bilinear (H.spatial F ht x (H.e t x i)) (H.e t x j) (H.e t x k)

def trace (F : SlabField 0 2) (z : Base) := ∑ i, second H F i i z

def dot (F : SlabField 0 2) (G : SlabField 0 1) (i : Pair) (z : Base) :=
  ∑ j, second H F i j z * first H G j z

def quadratic (z : Base) :=
  ((∑ i, ∑ j, second H H.χ i j z * second H H.χBar i j z) -
    trace H H.χ z * trace H H.χBar z) / 2

def mixed (z : Base) :=
  (∑ j, (second H H.χ 0 j z * second H H.χBar 1 j z -
    second H H.χ 1 j z * second H H.χBar 0 j z)) / 2

def divergence (F : SlabField 0 2) (ht : t ∈ Icc 0 s) (i : Pair) (x : X) :=
  ∑ j, gradTwo H F ht j j i x

def dTrace (F : SlabField 0 2) (ht : t ∈ Icc 0 s) (i : Pair) (x : X) :=
  ∑ j, gradTwo H F ht i j j x

structure Rows : Prop where
  incoming : ∀ t ∈ Icc 0 s, ∀ x i j, second H H.χBar i j (t,x) =
    -second H H.χ i j (t,x) - 2 * second H H.kP i j (t,x)
  gauss : ∀ t ∈ Icc 0 s, ∀ x, H.ρ (t,x) = -gauss H (t,x) + quadratic H (t,x)
  normal : ∀ t, ∀ ht : t ∈ Icc 0 s, ∀ x, sigma H (t,x) =
    gradOne H H.kappa ht 0 1 x - gradOne H H.kappa ht 1 0 x + mixed H (t,x)
  beta : ∀ t, ∀ ht : t ∈ Icc 0 s, ∀ x i, first H H.β i (t,x) =
    -divergence H H.χ ht i x + dTrace H H.χ ht i x +
    trace H H.χ (t,x) * first H H.kappa i (t,x) - dot H H.χ H.kappa i (t,x)
  betaBar : ∀ t, ∀ ht : t ∈ Icc 0 s, ∀ x i, betaBar H i (t,x) =
    divergence H H.χBar ht i x - dTrace H H.χBar ht i x +
    trace H H.χBar (t,x) * first H H.kappa i (t,x) - dot H H.χBar H.kappa i (t,x)

end Curvature.Optical.CutTrace
