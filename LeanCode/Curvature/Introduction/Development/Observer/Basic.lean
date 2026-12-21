import Curvature.Introduction.Development.Controlled
import Curvature.Geometry.ObserverSize
import Curvature.Geometry.BorelNorm

/-!
# Observer lengths and full leaf norms

Definition 137.41 (`st:zp-s208:observer-norms`). Every jet is formed
in the ambient manifold before evaluation at a leaf point. The measure
is the Borel volume of the whole embedded level and the norms can be
infinite. No field equation or product parametrization is required.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E Z M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [TopologicalSpace M] [ChartedSpace Z M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E Z} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ}

namespace Temporal.Space

variable {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t) (s : J) {m : ℕ}

def observerLength (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m)
    (p : Leaf J t s) : ℝ := h.slab.metric.observerNorm (h.slab.unit p.val) (A p)

def spatialLength (A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m)
    (p : Leaf J t s) : ℝ := (h.slab.slice_metric s).tensorNorm (A p)

def curvatureJet (j : ℕ) (p : Leaf J t s) : Tensor (TangentSpace I p.val) 0 (4+j) :=
  h.slab.metric.jetTensor j p.val

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local instance leaf_countable (r : J) : SecondCountableTopology (Leaf J t r) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

def volume := volumeMeasure (h.slab.slice_metric s)

def observerLp (A : ∀ p : Leaf J t s, Tensor (TangentSpace I p.val) 0 m) (q : ℝ≥0∞) :=
  eLpNorm (h.observerLength s A) q (h.volume s)

def spatialLp (A : ∀ p : Leaf J t s, Tensor (TangentSpace S p) 0 m) (q : ℝ≥0∞) :=
  eLpNorm (h.spatialLength s A) q (h.volume s)

def observerSize (j : ℕ) := h.observerLp s (h.curvatureJet s j) 2

/-- All orders through m with the new covariant index first. -/
def H (m : ℕ) : ℝ≥0∞ := ∑ j ∈ Finset.range (m+1), h.observerSize s j

theorem H_zero : h.H s 0 = h.observerSize s 0 := by simp [H]

theorem H_succ (m : ℕ) : h.H s (m+1) = h.H s m + h.observerSize s (m+1) :=
  Finset.sum_range_succ _ _

theorem H_mono : Monotone (h.H s) :=
  monotone_nat_of_le_succ fun m => by rw [h.H_succ]; exact le_self_add

theorem observerSize_le_H {j m : ℕ} (hj : j ≤ m) : h.observerSize s j ≤ h.H s m :=
  Finset.single_le_sum (f := h.observerSize s) (fun _ _ => bot_le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem H_lt_top_iff (m : ℕ) :
    h.H s m < ⊤ ↔ ∀ j ≤ m, h.observerSize s j < ⊤ := by
  simp only [H,ENNReal.sum_lt_top,Finset.mem_range,Nat.lt_succ_iff]

end Temporal.Space

namespace Development
variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (s : J)

abbrev H (m : ℕ) : ℝ≥0∞ := d.space.H s m

theorem H_zero : d.H s 0 = d.curvatureSize s := d.space.H_zero s

theorem ambientLp_univ {m : ℕ} (A : ∀ p : Leaf J.toDomain t s, Tensor (TangentSpace I p.val) 0 m)
    (q : ℝ≥0∞) : d.ambientLp s univ A q = d.space.observerLp s A q := by
  rw [ambientLp,Measure.restrict_univ]
  rfl

theorem spatialLp_univ {m : ℕ} (A : ∀ p : Leaf J.toDomain t s, Tensor (TangentSpace S p) 0 m)
    (q : ℝ≥0∞) : d.spatialLp s univ A q = d.space.spatialLp s A q := by
  rw [spatialLp,Measure.restrict_univ]
  rfl

end Development
end Curvature
