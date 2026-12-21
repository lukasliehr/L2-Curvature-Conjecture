import Curvature.Introduction.Development.CurvatureContinuity.Compact
import Curvature.Introduction.Development.CurvatureContinuity.Labels

/-!
# Continuity and finiteness of leaf curvature

Lemma `st:fd208-1:curvature-continuity`. Use the initial Borel volume
on the labels. On a relative neighbourhood of each time, both fields
are controlled outside one common compact set. The curvature bound
there can be made arbitrarily small. For the second form we only need
finiteness on each individual leaf.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open CurvatureContinuity

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

/-- The compact interval and second-form bound are chosen before the
accuracy. Only the compact subset of the labels varies with it. -/
theorem local_tail (ha : d.Admissible) (a : J) :
    ∃ B : Set J, IsCompact B ∧ B ∈ 𝓝 a ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → ∃ K : Set D.M, IsCompact K ∧ ∀ s ∈ B,
        eLpNorm (d.curvatureLength s ∘ d.slice s) 2 ((volumeMeasure D.metric).restrict Kᶜ) ≤
          ENNReal.ofReal δ ∧
        eLpNorm (d.secondLength s ∘ d.slice s) 2 ((volumeMeasure D.metric).restrict Kᶜ) ≤
          ENNReal.ofReal C := by
  obtain ⟨U, hU, A, w⟩ := ha a
  obtain ⟨B, hb, ho, hc, hn⟩ := Time.Forward.compact_window U.isOpen hU
  obtain ⟨r, C, hr, hC, htail⟩ := d.end_curvature w hb hc
  refine ⟨B, hc, hn, C, hC, ?_⟩
  intro δ hδ
  let R := max r (C / δ)
  have hR : r ≤ R := le_max_left _ _
  have hp : 0 < R := by linarith
  have he : C / R ≤ δ := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ hδ).mp (le_max_right _ _)
  obtain ⟨K, hK, hfar⟩ := d.proper_end_window w hb ho hc (by linarith : 1 < 2 * R)
  refine ⟨K, hK, ?_⟩
  intro s hs
  have hsub : d.slice s '' Kᶜ ⊆ Green.endTail (A.slice ⟨s,hb hs⟩).chart (2 * R) :=
    image_subset_iff.mpr fun x hx => hfar ⟨s,hs⟩ x hx
  have hm := Measure.restrict_mono_set (d.volume s) hsub
  obtain ⟨hu, hv⟩ := htail ⟨s,hs⟩ R hR
  rw [d.size_labels_restrict, d.size_labels_restrict]
  exact ⟨(eLpNorm_mono_measure _ hm).trans (hu.trans (ENNReal.ofReal_le_ofReal he)),
    (eLpNorm_mono_measure _ hm).trans hv⟩

/-- Admissibility provides all the exterior information needed here.
The unit normal is already continuous for the given temporal slab. -/
theorem curvature_continuity (ha : d.Admissible) :
    (∀ s : J, d.curvatureSize s < ⊤) ∧
    Continuous (fun s : J => (d.curvatureSize s).toReal) ∧
    (∀ s : J, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤) := by
  let μ := volumeMeasure D.metric
  letI : IsLocallyFiniteMeasure μ := (D.metric.toSmoothMetric.volumeMeasure_properties
    (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  let f := fun s : J => d.curvatureLength s ∘ d.slice s
  have hf : Continuous (Function.uncurry f) := d.continuous_curvature_labels
  have he (s : J) : d.curvatureSize s = eLpNorm (f s) 2 μ :=
    (d.size_labels s (d.curvatureLength s)).symm
  have hfin (s : J) :
      eLpNorm (f s) 2 μ < ⊤ ∧ eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤ := by
    obtain ⟨B, _, hn, C, hC, ht⟩ := d.local_tail ha s
    obtain ⟨K, hK, hb⟩ := ht 1 zero_lt_one
    obtain ⟨hu, hv⟩ := hb s (mem_of_mem_nhds hn)
    have hs := hf.comp (show Continuous (fun x : D.M => (s,x)) from continuous_const.prodMk continuous_id)
    change Continuous (f s) at hs
    rw [← d.size_labels s (d.secondLength s)]
    exact ⟨(compact_comparison hs hK zero_le_one hu).1,
      (compact_comparison (d.continuous_second_labels s) hK hC hv).1⟩
  simp_rw [he]
  refine ⟨fun s => (hfin s).1, continuous_iff_continuousAt.mpr ?_, fun s => (hfin s).2⟩
  intro s
  obtain ⟨B, hc, hn, C, _, ht⟩ := d.local_tail ha s
  refine continuous_of_uniform_tails hf hc hn ?_
  intro δ hδ
  obtain ⟨K, hK, hb⟩ := ht δ hδ
  exact ⟨K, hK, fun r hr => (hb r hr).1⟩

end Curvature.Development
