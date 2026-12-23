import Curvature.Introduction.Size
import Curvature.Recovery.Lengths
import Curvature.Recovery.TimeWord.LeafGauss

/-!
# Intrinsic norms and frame components on a leaf

For Lemma `st:fd177-1:curvature` and Proposition `st:a25-cap-data:restart`. The leaf frame is
orthonormal, so the intrinsic length of a covariant tensor is the square-sum length of its frame
components. In `L²` each component is bounded by the intrinsic norm of the tensor, and the
intrinsic norm by the sum of the norms of the components.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open Connection (Level Setting)
open Conversion (component)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X volumeMeasure)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → M}
  (L : Level I 𝓘(ℝ,X) t s j) {q : ℕ} (T : Cap.Ambient 𝓘(ℝ,X) N 0 q)

/-- The intrinsic length is the length of the array of all frame components. -/
theorem length_components (x : N) :
    (C.spatial L).tensorNorm (T x) = arrayNorm fun V => component C L T V x := by
  have h := (C.spatial L).covariant_square_ortho (C.leafFrame L x) (C.leafFrame_orthonormal L x)
    (T x)
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (arrayNorm_nonneg _)).mp (h.trans ?_)
  rw [arrayNorm_sq]
  rfl

theorem component_le_length (V : Fin q → Fin 3) (x : N) :
    |component C L T V x| ≤ (C.spatial L).tensorNorm (T x) := by
  rw [length_components C L T x]
  refine abs_le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
  rw [arrayNorm_sq]
  exact Finset.single_le_sum (f := fun V => component C L T V x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ V)

variable [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

/-- A frame component is bounded by the intrinsic norm. -/
theorem component_norm_le (V : Fin q → Fin 3) :
    eLpNorm (component C L T V) 2 (volumeMeasure (C.spatial L)) ≤ (C.spatial L).tensorL2 T :=
  eLpNorm_mono_real fun x => component_le_length C L T V x

/-- The intrinsic norm is bounded by the sum of the norms of the frame components. -/
theorem tensorL2_le_components (hT : ∀ V, Continuous (component C L T V)) :
    (C.spatial L).tensorL2 T ≤
      ∑ V, eLpNorm (component C L T V) 2 (volumeMeasure (C.spatial L)) := by
  refine (extended_sum (f := fun x => (C.spatial L).tensorNorm (T x))
    (a := fun V x => |component C L T V x|) (by norm_num)
      (fun V => (hT V).abs.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)).trans_eq
        (Finset.sum_congr rfl fun V _ => eLpNorm_norm (component C L T V))
  rw [length_components C L T x,Real.norm_of_nonneg (arrayNorm_nonneg _)]
  exact Strategy.norm_le_sum _

end Curvature.Recovery.CapWords
