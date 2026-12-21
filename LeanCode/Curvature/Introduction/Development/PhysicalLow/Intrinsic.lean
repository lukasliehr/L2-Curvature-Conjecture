import Curvature.Introduction.Development.LeafEstimates
import Curvature.Introduction.Development.PhysicalWindow
import Curvature.Green.LogLapse.Basic

/-!
# The intrinsic low bound on a physical window

For `st:a2-physical-low:packet`, remove a compact cap from the initial
labels to prove noncompactness, then transfer it through each slice.
Admissibility and the direct second-form test are alternative inputs.
All estimates remain on the original full fibres.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Green.LogLapse (K dK R)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {U : Set J} {K₀ v : ℝ}

include d in
theorem leaf_noncompact (he : D.AsymptoticallyFlat) (s : J) :
    NoncompactSpace (Leaf J.toDomain t s) := by
  obtain ⟨c, hm, _⟩ := he
  have hn := (Green.endChart_cores c D.metric D.complete hm (by norm_num : (1:ℝ) < 2)).2.2
  exact not_compactSpace_iff.mp fun _ => hn (d.slice s).symm.toHomeomorph.compactSpace

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] Temporal.Space.leaf_countable

theorem second_finite (ha : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤)
    (s : J) (hs : s ∈ U) : eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤ :=
  ha.elim (fun h => (d.curvature_continuity h).2.2 s) (fun h => h s hs)

theorem lowOrder_eq (s : J) :
    d.lowOrder s =
      let γ := d.space.slab.slice_metric s
      let k := Tensor.ofFormField (d.space.spacelike s).k
      eLpNorm (dK γ k) 2 (volumeMeasure γ) +
        eLpNorm (K γ k) 4 (volumeMeasure γ) ^ 2 + eLpNorm (R γ) 2 (volumeMeasure γ) := by
  simp only [lowOrder, spatialLp, Measure.restrict_univ]
  rfl

theorem lowOrder_bound (h : d.Provisional K₀ v U) (s : J) (hs : s ∈ U)
    (hk : eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤) :
    d.lowOrder s ≤ ENNReal.ofReal (11*K₀) := by
  let L := d.maximal_vacuum s
  obtain ⟨c⟩ := d.leaf_cutoffs s
  have hW : L.WSize b₀ 0 2 ≤ ENNReal.ofReal K₀ :=
    (d.WSize_eq s 0).trans_le (h.bound s hs).1
  have hd := L.low_recovery h.nonnegative c
    ((L.kMemL2_iff_finite b₀).mp ((d.second_mem_iff s).mpr hk)) hW
  have he : L.spatial.tensorLp b₀ 4 univ L.kTensor =
      eLpNorm (d.secondLength s) 4 (d.volume s) := by
    rw [IsRiemannian.tensorLp, IsRiemannian.scalarLp_univ]
    exact eLpNorm_completion_eq (μ := d.volume s) L.continuous_kLength.aestronglyMeasurable 4
  rw [← d.datum_P, d.datum_P_zero_volume, he, add_assoc, add_comm] at hd
  rw [d.lowOrder_eq]
  exact hd

end Curvature.Development
