import Curvature.Atoms.Setting.Family
import Curvature.Atoms.Sheet.Measure
import Curvature.Strategy.SignedFamily.Face

/-!
# The faces of a signed phase as members of a family

A level of a fixed signed optical phase over a time interval is a face in the sense of (N) in
`st:bobo6:setting`, with birth at the left end. Its generator is `T + σN` and its measure is the
measure of the level. This is a part of `st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.SignedPhase

open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "A" => 𝓡∂ 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    {σ : ℝ} {u : M → ℝ} (a : SignedPhase (V := X) A g J t (Leaf J t) (inclusion J t) σ u)
    (hI : HasChartExtensions A A (id : M → M)) {r s : ℝ} (hrs : r < s)
    (hJ : J.carrier = Icc r s) (v : ℝ)

/-- The level `u = v` over the whole interval, with birth at the left end. -/
def fullFace : Atoms.Face g J t s :=
  letI := (a.null.faceAtlas (-σ * v)).charted
  letI := (a.null.faceAtlas (-σ * v)).manifold
  letI := sheet_countable (oriented σ u) (-σ * v)
  { birth := ⟨r,hJ ▸ left_mem_Icc.mpr hrs.le⟩
    before := hrs
    carrier := Sheet (oriented σ u) (-σ * v)
    j := Subtype.val
    face := a.null.nullFace a.optical hI hrs hJ (-σ * v) }

omit [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
theorem fullFace_range : range (a.fullFace hI hrs hJ v).j = {p | t p ∈ Icc r s ∧ u p = v} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨hJ ▸ a.null.values q.val,(a.level v).ge q.property⟩
  · rintro ⟨-,hv⟩
    exact ⟨⟨p,(a.level v).le hv⟩,rfl⟩

omit [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] in
theorem fullFace_generator (q : (a.fullFace hI hrs hJ v).carrier) :
    (a.fullFace hI hrs hJ v).face.L q = a.null.L ((a.fullFace hI hrs hJ v).j q) :=
  a.null.nullFace_L a.optical hI hrs hJ (-σ * v) q

theorem fullFace_measure :
    (a.fullFace hI hrs hJ v).face.faceMeasure.map (a.fullFace hI hrs hJ v).j = a.face v := by
  letI := (a.null.faceAtlas (-σ * v)).charted
  letI := (a.null.faceAtlas (-σ * v)).manifold
  letI := sheet_countable (oriented σ u) (-σ * v)
  rw [SignedPhase.face]
  exact congrArg (Measure.map Subtype.val) (a.null.nullFace_measure a.optical hI hrs hJ (-σ * v))

end Curvature.Coarea.SignedPhase
