import Curvature.Introduction.Propagation.Observer
import Curvature.Introduction.Development.CurvatureContinuity.Labels
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Observer integrals in fixed labels

Lemma 1.24 (st:fe001-1:integrals). The normal product preserves the
label volume, including both attained time faces. The ambient length
is continuous jointly in the labels and time. The lower limit first
uses Fatou for each L² norm, then for the finite counting measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

namespace Development
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def labelLength (s : J) (j : ℕ) (x : D.M) :=
  d.space.observerLength s (d.space.curvatureJet s j) (d.slice s x)

theorem labelLength_continuous (j : ℕ) :
    Continuous (fun z : J × D.M => d.labelLength z.1 j z.2) := by
  let L := d.space.slab
  exact L.metric.continuous_observerNorm_regular d.product.homeo.continuous
    (fun z => L.unit (d.product.homeo z))
    (fun a => (L.normal_continuous a).comp d.product.homeo.continuous.continuousOn
      (fun _ hx => hx))
    (L.metric.regular_jetTensor d.space.atlas (finBasis ℝ E) j)

theorem observerQ_labels (j : ℕ) :
    Continuous (fun z : J × D.M => d.space.observerQ z.1 j (d.slice z.1 z.2)) := by
  simp_rw [d.space.observerQ_eq]
  exact (d.labelLength_continuous j).pow 2

variable [MeasurableSpace M] [BorelSpace M]
attribute [local instance] Temporal.Space.leaf_countable

def observerIntegral (s : J) (j : ℕ) (U : Set D.M) :=
  ∫⁻ p in d.slice s '' U, ENNReal.ofReal (d.space.observerQ s j p) ∂d.volume s

theorem observerIntegral_label (s : J) (j : ℕ) (U : Set D.M) :
    d.observerIntegral s j U =
      ∫⁻ x in U, ENNReal.ofReal (d.space.observerQ s j (d.slice s x)) ∂volumeMeasure D.metric := by
  have hm : MeasurableEmbedding (d.slice s) := (d.slice s).toHomeomorph.measurableEmbedding
  have h : MeasurePreserving (d.slice s) (volumeMeasure D.metric) (d.volume s) :=
    ⟨hm.measurable,d.volume_slice_map s⟩
  rw [observerIntegral,← (h.restrict_image_emb hm U).map_eq,hm.lintegral_map]

theorem observerIntegral_univ (s : J) (j : ℕ) :
    d.observerIntegral s j univ = d.space.observerSize s j ^ 2 := by
  rw [observerIntegral,image_univ,show range (d.slice s) = univ from (d.slice s).surjective.range_eq,Measure.restrict_univ,
    d.space.observerSize_sq]
  rfl

theorem observerIntegral_compact (m : ℕ) {U : Set D.M} {V : Set J}
    (hU : IsCompact U) (hV : IsCompact V) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ V, ∀ j ≤ m, d.observerIntegral s j U ≤ C := by
  letI : IsLocallyFiniteMeasure (volumeMeasure D.metric) :=
    (D.metric.toSmoothMetric.volumeMeasure_properties _).1
  choose B hB using fun j => (hV.prod hU).exists_bound_of_continuousOn
    (d.observerQ_labels j).continuousOn
  let b := ∑ j ∈ Finset.range (m+1), ENNReal.ofReal (B j)
  refine ⟨b * volumeMeasure D.metric U,ENNReal.mul_lt_top
    (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top) hU.measure_lt_top,?_⟩
  intro s hs j hj
  rw [d.observerIntegral_label,← setLIntegral_const]
  apply setLIntegral_mono' hU.measurableSet
  intro x hx
  have hb : d.space.observerQ s j (d.slice s x) ≤ B j :=
    (Real.le_norm_self _).trans (hB j (s,x) ⟨hs,hx⟩)
  exact (ENNReal.ofReal_le_ofReal hb).trans (Finset.single_le_sum
    (f := fun k => ENNReal.ofReal (B k)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem observerSize_labels (s : J) (j : ℕ) :
    d.space.observerSize s j = eLpNorm (d.labelLength s j) 2 (volumeMeasure D.metric) :=
  (d.size_labels s (d.space.observerLength s (d.space.curvatureJet s j))).symm

private theorem norm_liminf {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} {f : P → Z → ℝ}
    (hf : Continuous (fun z : P × Z => f z.1 z.2)) {s : P} {u : ℕ → P}
    (hu : Tendsto u atTop (𝓝 s)) :
    eLpNorm (f s) 2 μ ≤ liminf (fun i => eLpNorm (f (u i)) 2 μ) atTop := by
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun i => f (u i)) (fun i => ?_) _
    (Eventually.of_forall fun x => ?_)
  · exact (hf.comp ((continuous_const (y := u i)).prodMk continuous_id)).aestronglyMeasurable
  · have H : Tendsto (fun n => (u n,x)) atTop (𝓝 (s,x)) :=
      hu.prodMk_nhds (tendsto_const_nhds (x := x))
    exact (hf.tendsto (s,x)).comp H

theorem observerSize_liminf (j : ℕ) {s : J} {u : ℕ → J} (hu : Tendsto u atTop (𝓝 s)) :
    d.space.observerSize s j ≤ liminf (fun i => d.space.observerSize (u i) j) atTop := by
  simp_rw [d.observerSize_labels]
  exact norm_liminf (f := fun r => d.labelLength r j) (d.labelLength_continuous j) hu

theorem H_liminf (m : ℕ) {s : J} {u : ℕ → J} (hu : Tendsto u atTop (𝓝 s)) :
    d.H s m ≤ liminf (fun i => d.H (u i) m) atTop := by
  have hh := lintegral_liminf_le (u := atTop)
    (μ := Measure.count.restrict (↑(Finset.range (m+1)) : Set ℕ))
    (f := fun i j => d.space.observerSize (u i) j) (fun _ => measurable_of_countable _)
  simp only [lintegral_finset,Measure.count_singleton,mul_one] at hh
  exact (Finset.sum_le_sum (s := Finset.range (m+1)) fun j _ =>
    d.observerSize_liminf j hu).trans hh

end Development
end Curvature
