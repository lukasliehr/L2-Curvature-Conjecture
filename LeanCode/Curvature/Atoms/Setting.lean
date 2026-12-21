import Curvature.Atoms.Setting.Arrays
import Curvature.Atoms.Setting.FaceCut
import Curvature.Atoms.Setting.Tensors

/-!
# Framed maximal slabs, tests and null families

Part 16, Definition 105.2 (`st:bobo6:setting`).

* `FramedSlab`, its `setting`, `coordinates`, `strip`, `measures` and
  `mixed` implement (F), including the Cauchy test for the translated
  clock and the normal flow based on any leaf.
* `Test`, `stress`, `deformation`, `FramedSlab.energy` and
  `FramedSlab.integrable` implement (T), (Q) and the regional integrals.
* The `Face` carrier and birth time can vary through a family.
  `NullFace.on_cut` and `NullFace.of_cut` allow either description
  of the embedding, with the same generator, induced area and measure
  by `cut_generator`, `cut_area` and `cut_measure`.
* The hypotheses (H0)–(H5) remain separate predicates. Their conjunction
  uses a single constant and includes the case of an empty family.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "r3" => (EuclideanSpace.basisFun (Fin 3) ℝ)
local notation "r4" => (EuclideanSpace.basisFun (Fin 4) ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : FramedSlab g J t a b o)

include h in
theorem Face.leaf_embedding (H : Face g J t b) (s : J) :
    letI := (H.face.charts s.val).charted
    Topology.IsEmbedding (H.leafMap s) ∧ ContMDiff 𝓘(ℝ,Bel.Boundary.Plane) S ∞ (H.leafMap s) ∧
    (∀ p, Function.Injective (mfderiv 𝓘(ℝ,Bel.Boundary.Plane) S (H.leafMap s) p)) := by
  letI := (H.face.charts s.val).charted
  let L := h.slab.connection_level s
  obtain ⟨k,hk,he,hs,hi,_,_⟩ := H.face.in_leaf L.smooth L.embedding L.injective L.full
  have heq : k = H.leafMap s := funext fun p => Subtype.ext (congrFun hk p)
  rw [← heq]
  exact ⟨he,hs,hi⟩

namespace FramedSlab

include h in
theorem leaf_gradient {f : M → ℝ} (hf : SmoothScalar A f) (s : J) (p : Leaf J t s) :
    mfderiv S A (inclusion J t s) p
        (gradient S (inducedField S A (inclusion J t s) g) (f ∘ inclusion J t s) p) =
      spatialGradient A g t f p.val :=
  spatial_on_leaf h.slab.metric.toSmoothMetric h.slab.timelike (h.slab.level s).smooth
    (h.slab.level s).spatial (h.slab.tangent s) hf p

theorem leaf_second (s : J) (p : Leaf J t s) (i k : Fin 3) :
    (h.slab.level s).second p (h.leafFrame s p i) (h.leafFrame s p k) =
      h.setting.k i k p.val :=
  h.setting.leafK_entry (h.slab.connection_level s) p i k

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local instance countableLevel (s : J) : SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Borel convention (C3) for complex integrands, including real ones by
scalar inclusion. The exceptional sections have integral zero. -/
theorem signed {f : M → ℂ} (hf : Measurable f) (hi : Integrable f h.slab.spaceVolume) :
    let u := fun p => lapse A g t p • f p
    let κ := h.slab.slab.slice r3
    MeasurableSet (Coarea.finiteSections κ u) ∧
    (∀ᵐ r ∂volume.restrict J.carrier, r ∈ Coarea.finiteSections κ u) ∧
    Measurable (Coarea.sectionIntegral κ u) ∧
    Integrable (Coarea.sectionIntegral κ u) (volume.restrict J.carrier) ∧
    (∫ p, f p ∂h.slab.spaceVolume) = ∫ r in J.carrier, Coarea.sectionIntegral κ u r :=
  h.slab.slab.coarea_complex r4 r3 hf hi

theorem energy_finite [T2Space M] {f : M → ℝ} (hf : Test A f) (s : J) :
    h.energy f s < ⊤ := by
  have hi := (h.integrable hf s univ).2
  rw [preimage_univ,integrableOn_univ] at hi
  rw [h.energy_eq]
  exact hi.lintegral_lt_top

/-- A set of time-labelled faces with one common constant. The same
Borel region in (H0) must work for all tests at its particular face
and pair of times. -/
structure Conditions (family : Set (Face g J t b)) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  H0 : ∀ H ∈ family, H.H0 h
  H12 : ∀ H ∈ family, H.face.WeakRegular C
  H3 : ∀ H ∈ family, H.H3 h C
  H4 : ∀ H ∈ family, H.H4 h C
  H5 : ∀ H ∈ family, H.H5 h C

/-- All sizes are extended, and the empty supremum is zero. -/
def faceSup (family : Set (Face g J t b)) (f : Face g J t b → ℝ≥0∞) := ⨆ H ∈ family, f H

omit [IsManifold (𝓡∂ 4) ∞ M] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] in
@[simp] theorem faceSup_empty (f : Face g J t b → ℝ≥0∞) : faceSup ∅ f = 0 := by
  simp [faceSup]

end FramedSlab
end Curvature.Atoms
