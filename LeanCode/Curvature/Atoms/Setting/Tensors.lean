import Curvature.Atoms.Setting.Family

/-!
# The tensor trace condition on each face strip

Definition 105.2 (`st:bobo6:setting`), part (H3). The value at an index
is a spatial tensor, and the coordinate derivative below leaves that
index fixed. Smoothness is tested in the given moving frame on the
actual closed strip. Values of the array outside the strip are arbitrary.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}

/-- Arrays of any fixed mixed valence. A single tensor uses the one-point
index type. The observation point remains on its original spatial leaf. -/
abbrev SliceArray (J : Time.Domain) (t : M → ℝ)
    [∀ s : J, ChartedSpace X (Leaf J t s)] (ι : Type*) (m n : ℕ) :=
  ∀ s : J, ι → Tensor.Field X (Leaf J t s) m n

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : FramedSlab g J t a b o) {ι : Type*} {m n : ℕ}

namespace FramedSlab

def arrayDerivative (u : SliceArray J t ι m n) : SliceArray J t ι m (n+1) :=
  fun s i => Tensor.covariantDerivative Initial.basis (h.slab.level s).spatial.toSmoothMetric (u s i)

def arrayLength [Fintype ι] (u : SliceArray J t ι m n) (p : M) : ℝ≥0∞ :=
  let r : J := ⟨t p,h.slab.values p⟩
  ENNReal.ofReal (Real.sqrt (∑ i, ((h.slab.level r).spatial.tensorNorm (u r i ⟨p,rfl⟩)) ^ 2))

def component (u : SliceArray J t ι m n) (i : ι) (w : Tensor.Index (Fin 3) m n) (p : M) : ℝ :=
  let r : J := ⟨t p,h.slab.values p⟩
  Tensor.components (h.leafFrame r ⟨p,rfl⟩) m n (u r i ⟨p,rfl⟩) w

end FramedSlab

namespace Face
variable (H : Face g J t b)

include h in
theorem birth_le : a ≤ H.birth.val := (h.slab.interval.le H.birth.property).1

def SmoothArray (u : SliceArray J t ι m n) : Prop :=
  let D := Time.Domain.closedInterval H.before
  let hD : D.carrier ⊆ J.carrier :=
    (Icc_subset_Icc_left (H.birth_le h)).trans h.slab.interval.ge
  let C := TimeCut.restrict h.slab.space (K := D) hD
  letI := C.charts
  ∀ i w, SmoothScalar A (h.component u i w ∘ (Subtype.val : TimeCut.Cut t D → M))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

def H3 (C : ℝ) : Prop :=
  ∀ (p : ℝ≥0∞), p = 2 ∨ p = 3 →
    ∀ {ι : Type*} [Fintype ι] {m n : ℕ} (u : SliceArray J t ι m n), H.SmoothArray h u →
      eLpNorm (h.arrayLength u ∘ H.j) p H.face.faceMeasure ≤ ENNReal.ofReal C *
        (h.mixedOn (Icc H.birth.val b) ⊤ 2 (h.arrayLength (h.arrayDerivative u)) +
          h.mixedOn (Icc H.birth.val b) ⊤ 2 (h.arrayLength u))

end Face
end Curvature.Atoms
