import Curvature.Measure.SliceMeasurable.Chart
import Mathlib.Topology.PartitionOfUnity

/-!
# Measurable and lower semicontinuous fibre integrals

For `st:fm175-1:slice-measurable`, use one countable continuous
partition of unity on the total space, independent of the time and
of the integrand. The charts are only required for a nontrivial
interval. A subsingleton interval needs no coordinate comparison.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal Manifold Topology

noncomputable section

namespace Curvature.SliceMeasurable

variable {J : Time.Interval} {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : M → J} [∀ s, ChartedSpace E (Fibre t s)]
    {g : ∀ s, BilinearField 𝓘(ℝ,E) (Fibre t s)} {b : OrthonormalBasis ι ℝ E}

def Covered (g : ∀ s, BilinearField 𝓘(ℝ,E) (Fibre t s)) (b : OrthonormalBasis ι ℝ E) : Prop :=
  Nontrivial J → ∀ x : M, ∃ C : Patch t g b, x ∈ C.e.source

private theorem partition_one {κ : Type*} (w : PartitionOfUnity κ M univ) (x : M) :
    (∑' i, ENNReal.ofReal (w i x)) = 1 := by
  rw [tsum_eq_sum (s := w.finsupport x) (fun i hi => ?_),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => w.nonneg i x), w.sum_finsupport (mem_univ x),
    ENNReal.ofReal_one]
  have h : w i x = 0 := by simpa [Function.mem_support] using hi
  rw [h,ENNReal.ofReal_zero]

variable [T2Space M] [SecondCountableTopology M]

private theorem partition [Nontrivial J] (h : Covered g b) :
    ∃ (S : Set M) (_ : S.Countable) (C : S → Patch t g b) (w : PartitionOfUnity S M univ),
      w.IsSubordinate (fun i => (C i).e.source) := by
  choose X hx using h inferInstance
  letI : LocallyCompactSpace J := locallyCompact J
  letI : ChartedSpace (J × E) M :=
    ⟨univ, fun x => (X x).e, hx, fun _ => mem_univ _⟩
  letI := ChartedSpace.locallyCompactSpace (J × E) M
  obtain ⟨S,hs,hS⟩ := isOpen_iUnion_countable (fun x => (X x).e.source)
    (fun x => (X x).e.open_source)
  have hc : univ ⊆ ⋃ i : S, (X i.val).e.source := by
    intro x _
    have he : x ∈ ⋃ i ∈ S, (X i).e.source := by rw [hS]; exact mem_iUnion.mpr ⟨x,hx x⟩
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp he
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,he⟩
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun i : S => (X i.val).e.open_source) hc
  exact ⟨S,hs,fun i => X i.val,w,hw⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [∀ s, IsManifold 𝓘(ℝ,E) 1 (Fibre t s)]
    (hg : ∀ s, SmoothMetric 𝓘(ℝ,E) (g s)) (b : OrthonormalBasis ι ℝ E)

def fibreIntegral (u : M → ℝ) (s : J) : ℝ≥0∞ :=
  ∫⁻ x : Fibre t s, ENNReal.ofReal (u x.val) ∂(hg s).volumeMeasure b

omit [T2Space M] in
private theorem partition_formula {S : Set M} [Countable S] (C : S → Patch t g b)
    (w : PartitionOfUnity S M univ) (hw : w.IsSubordinate (fun i => (C i).e.source))
    {u : M → ℝ} (hu : Measurable u) (s : J) :
    fibreIntegral hg b u s = ∑' i, (C i).localIntegral (fun x => w i x * u x) s := by
  have hm (i) : Measurable (fun x => w i x * u x) := (w i).continuous.measurable.mul hu
  have hs (i : S) : Function.support (fun x => w i x * u x) ⊆ (C i).e.source := by
    intro x hx
    apply hw i
    apply subset_tsupport
    exact fun h => hx (by simp [h])
  let f (i : S) (x : Fibre t s) := ENNReal.ofReal (w i x.val * u x.val)
  have he (i : S) : (C i).localIntegral (fun x => w i x * u x) s =
      ∫⁻ x, f i x ∂(hg s).volumeMeasure b := (C i).local_eq hg (hm i) (hs i) s
  rw [funext he, ← lintegral_tsum (f := f)
    (fun i => ((hm i).comp measurable_subtype_coe).ennreal_ofReal.aemeasurable)]
  refine lintegral_congr fun x => ?_
  simp only [f,ENNReal.ofReal_mul (w.nonneg _ _),ENNReal.tsum_mul_right,partition_one,one_mul]

theorem fibre_integral (h : Covered g b) {u : M → ℝ} (hu : Measurable u) :
    Measurable (fibreIntegral hg b u) ∧ (Continuous u → LowerSemicontinuous (fibreIntegral hg b u)) := by
  rcases subsingleton_or_nontrivial J with hs | hn
  · have hc : Continuous (fibreIntegral hg b u) := continuous_of_discreteTopology
    exact ⟨hc.measurable, fun _ => hc.lowerSemicontinuous⟩
  obtain ⟨S,hs,C,w,hw⟩ := partition h
  letI : Countable S := hs.to_subtype
  rw [funext (partition_formula hg b C w hw hu)]
  exact ⟨Measurable.tsum (fun i => (C i).local_measurable ((w i).continuous.measurable.mul hu)),
    fun hc => lowerSemicontinuous_tsum fun i => (C i).local_lower ((w i).continuous.mul hc)⟩

end Curvature.SliceMeasurable
