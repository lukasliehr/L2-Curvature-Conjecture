import Curvature.Registration.MatchedData.Reference
import Curvature.Registration.ReferenceSlab.Derivative

/-!
# The four reference suprema and the two physical suprema

Definition 32.15 (`st:fm034-2:matched-data`). The slice norms use the
full fibres and their own induced measure. Each time supremum is taken
separately, with both caps included. The bounds in extended nonnegative
reals require finiteness even before the first comparison estimate.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ)
    [∀ s : J, ChartedSpace X (Leaf J t s)]

/-- The spatial covector d log n, restricted to the given leaf. -/
def capDlog (a : J) (x : Leaf J t a) : Tensor (TangentSpace S x) 0 1 :=
  (Tensor.oneFormEquiv _).symm
    (mvfderiv S (fun q : Leaf J t a => Real.log (lapse I g t q.val)) x).toLinearMap

end Leaf

namespace CapReference
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

def w (x : M) := dkLength I R.metric τ R.atlas R.timelike x

def logSup : ℝ≥0∞ :=
  ⨆ a : J, ⨆ x : Leaf J τ a, ENNReal.ofReal ((R.spatial a).tensorNorm (capDlog I g J τ a x))

variable [MeasurableSpace M] [BorelSpace M]

local instance leaf_countable (L : M → Prop) : SecondCountableTopology (Subtype L) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def qLp (z : ℝ≥0∞) := ⨆ a : J,
  eLpNorm (fun x : Leaf J τ a => R.q x.val) z (volumeMeasure (R.spatial a))

def wLp := ⨆ a : J,
  eLpNorm (fun x : Leaf J τ a => R.w x.val) 2 (volumeMeasure (R.spatial a))

def Bounded : Prop :=
  R.qLp 2 + R.qLp 6 + R.wLp + R.logSup ≤ ENNReal.ofReal (p.M * p.η)

end CapReference

namespace Physical
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)

def logSup : ℝ≥0∞ :=
  ⨆ s : J, ⨆ x : Leaf J t s, ENNReal.ofReal
    ((h.slice_riemannian s).tensorNorm (capDlog I g J t s x))

variable [MeasurableSpace M] [BorelSpace M]

local instance leaf_countable (L : M → Prop) : SecondCountableTopology (Subtype L) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def kL4Sup : ℝ≥0∞ := ⨆ s : J, eLpNorm (fun x : Leaf J t s =>
  (h.slice_riemannian s).tensorNorm (Tensor.ofFormField (h.second s) x)) 4
    (volumeMeasure (h.slice_riemannian s))

end Physical
end Curvature.Registration
