import Curvature.Introduction.Development
import Curvature.Introduction.Size
import Curvature.Introduction.VolumeRadius
import Curvature.DivCurl.Exhaustion
import Curvature.Sequence.CoverChart
import Curvature.Geometry.MaximalSlab.Geometry

/-!
# Standing assumptions on a prescribed smooth development

For `st:global-maximal:setting` keep initial finiteness at order
zero separate from the leafwise cutoff condition and every provisional
bound. The clock interval can have an unattained upper endpoint. The
curvature uses all four ambient slots at each point of the full leaf.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

structure Standing : Prop where
  end_data : D.AsymptoticallyFlat
  initial : D.P 0 < ⊤
  volume : 0 < volumeRadius D.metric 1
  smooth : d.Smooth

abbrev tolerance : ℝ := Sequence.CoverChart.δ

theorem tolerance_eq : tolerance = 1 / 20 := rfl

def slice (s : J) : D.M ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t s :=
  d.product.diffeo d.space s

def transport (s : J) :
    Leaf J.toDomain t ⟨0,J.zero⟩ ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t s :=
  d.initialMap.symm.trans (d.slice s)

theorem initial_inverse (p : Leaf J.toDomain t ⟨0,J.zero⟩) :
    d.initialMap.symm p = (d.product.homeo.symm p.val).2 :=
  d.product.diffeo_symm_apply d.space _ p

theorem transport_apply (s : J) (p : Leaf J.toDomain t ⟨0,J.zero⟩) :
    (d.transport s p).val = F (s.val,d.product.label p.val) := by
  change F (s.val,d.initialMap.symm p) = _
  rw [d.initial_inverse]
  rfl

theorem transport_zero (p : Leaf J.toDomain t ⟨0,J.zero⟩) :
    d.transport ⟨0,J.zero⟩ p = p := d.initialMap.apply_symm_apply p

theorem transport_initial (s : J) (x : D.M) : d.transport s (d.initialMap x) = d.slice s x :=
  congrArg (d.slice s) (d.initialMap.symm_apply_apply x)

theorem Standing.normal_product {d : Development D I J g t ι F} (h : d.Standing) :
    Temporal.ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ ι F ∧
      EqOn F (fun z => d.space.trajectory h.smooth d.cauchy (ι z.2) z.1)
        (J.carrier ×ˢ univ) ∧ ∀ s : J, ∀ x, t (F (s.val,x)) = s.val :=
  ⟨d.smooth_product h.smooth,d.trajectory_eq h.smooth,fun s => d.product.level s.val s.property⟩

def secondLength (s : J) (p : Leaf J.toDomain t s) : ℝ :=
  (d.space.slab.slice_metric s).tensorNorm (Tensor.ofFormField (d.space.spacelike s).k p)

def curvature (s : J) (p : Leaf J.toDomain t s) : Tensor (TangentSpace I p.val) 0 4 :=
  d.space.slab.metric.jetTensor 0 p.val

def curvatureLength (s : J) (p : Leaf J.toDomain t s) : ℝ :=
  d.space.slab.metric.observerNorm (d.space.slab.unit p.val) (d.curvature s p)

variable [MeasurableSpace M] [BorelSpace M]

local instance countable_level (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def volume (s : J) := volumeMeasure (d.space.slab.slice_metric s)
def radius (s : J) := volumeRadius (d.space.slab.slice_metric s) 1
def curvatureSize (s : J) := eLpNorm (d.curvatureLength s) 2 (d.volume s)

/-- Condition (L) on every full leaf, with no uniform bound required. -/
def ConditionL : Prop :=
  ∀ s : J, MemLp (d.secondLength s) 2 (d.volume s) ∧
    Nonempty (d.space.slab.slice_metric s).CutoffSequence

/-- Provisional bounds on a set of times. One usually takes an
order-convex set. The signs belong to the parameters of the condition. -/
structure Provisional (K v : ℝ) (U : Set J) : Prop where
  nonnegative : 0 ≤ K
  positive : 0 < v
  bound : ∀ s ∈ U, d.curvatureSize s ≤ ENNReal.ofReal K ∧ ENNReal.ofReal v ≤ d.radius s

theorem Provisional.restrict {d : Development D I J g t ι F} {K v : ℝ} {U V : Set J}
    (h : d.Provisional K v U) (hs : V ⊆ U) : d.Provisional K v V :=
  ⟨h.nonnegative,h.positive,fun s h' => h.bound s (hs h')⟩

end Curvature.Development
