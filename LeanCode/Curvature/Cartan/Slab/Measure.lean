import Curvature.Cartan.Slab.Basic
import Curvature.Measure.Coarea.Temporal.Measures

/-!
# Reference slab density

Definition 122.7 (`st:cartan-wave:slab`), proof step 1. Volume is the
positive metric measure. The unweighted slice integral uses the same
boundaryless fibres as the geometric setting. Neither compactness of
the full leaves nor a uniform positive lower lapse bound is needed.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

namespace ReferenceSlab

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} (h : ReferenceSlab C J a b Φ)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E)

local instance leafCountable (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Each full leaf uses its own induced positive metric. -/
def μ (s : J) : Measure (Leaf J t s) := Harmonic.volumeMeasure (C.spatial (h.level s))

def spacetime : Measure M := h.slab.dV e

def timeSlices : Measure M := h.slab.joint (EuclideanSpace.basisFun (Fin 3) ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_volume (s : J) :
    h.μ s = h.slab.sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) s := rfl

theorem measure_identity :
    h.spacetime e = h.timeSlices.withDensity (fun p => ENNReal.ofReal (lapse I g t p)) :=
  h.slab.dV_eq_withDensity e _

theorem caps_null : h.spacetime e (t ⁻¹' {a.val,b}) = 0 := by
  rw [← h.boundary]
  exact h.slab.dV_boundary e

theorem null_iff (A : Set M) : h.spacetime e A = 0 ↔ h.timeSlices A = 0 :=
  h.slab.null_iff e _ A

theorem finite_compact (K : Set M) (hK : IsCompact K) :
    h.spacetime e K < ⊤ ∧ h.timeSlices K < ⊤ :=
  ⟨(h.slab.dV_properties e).2.1 K hK, (h.slab.joint_properties _).2.1 K hK⟩

theorem sigma_finite : SigmaFinite (h.spacetime e) ∧ SigmaFinite h.timeSlices ∧
    ∀ s : J, SigmaFinite (h.μ s) :=
  ⟨(h.slab.dV_properties e).2.2, (h.slab.joint_properties _).2.2,
    fun s => (h.slab.sliceVolume_properties _ s).2.2⟩

end ReferenceSlab
end Curvature.Cartan
