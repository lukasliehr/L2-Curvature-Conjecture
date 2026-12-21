import Curvature.Measure.SliceMeasurable.Partition
import Curvature.Geometry.OpenVolume
import Curvature.Measure.Coarea.FoliationChart.Bounds

/-!
# Measurability and lower semicontinuity of slice norms

Part 17, `st:fm175-1:slice-measurable`. Use the extended norm with no
finiteness requirement. A continuous restriction to a single fibre
suffices for the supremum there. For time supremum equality require
a nontrivial interval. At spatial dimension zero `Coarea.zero_volume`
identifies the same metric volume with counting measure.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal ContDiff Manifold Topology

noncomputable section

namespace Curvature.SliceMeasurable

variable {J : Time.Interval} {M E : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : M → J} [∀ s, ChartedSpace E (Fibre t s)]
    [∀ s, IsManifold 𝓘(ℝ,E) ∞ (Fibre t s)]
    {g : ∀ s, BilinearField 𝓘(ℝ,E) (Fibre t s)}
    (hg : ∀ s, IsRiemannian 𝓘(ℝ,E) (g s)) (b : OrthonormalBasis ι ℝ E)
    {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {u : M → W} {p : ℝ≥0∞}

/-- For a finite array take `W = EuclideanSpace ℝ F`. -/
def size (p : ℝ≥0∞) (u : M → W) (s : J) : ℝ≥0∞ :=
  eLpNorm (fun x : Fibre t s => u x.val) p ((hg s).volumeMeasure b)

omit [T2Space M] [MeasurableSpace W] [BorelSpace W] in
private theorem finite_formula (hp : 1 ≤ p) (hfin : p < ⊤) (u : M → W) :
    size hg b p u = (fun z : ℝ≥0∞ => z ^ (1 / p.toReal)) ∘
      fibreIntegral (fun s => (hg s).toSmoothMetric) b (fun x => ‖u x‖ ^ p.toReal) := by
  funext s
  rw [size,eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hfin.ne]
  simp only [Function.comp_def, fibreIntegral]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]

omit [T2Space M] in
private theorem superlevel (hu : Measurable u) (c : ℝ≥0∞) :
    size hg b ⊤ u ⁻¹' Ioi c =
      (fibreIntegral (fun s => (hg s).toSmoothMetric) b
        ({x | c < ‖u x‖ₑ}.indicator (fun _ => (1:ℝ)))) ⁻¹' Ioi 0 := by
  ext s
  let μ := (hg s).volumeMeasure b
  let f (x : Fibre t s) := ‖u x.val‖ₑ
  let S := {x : Fibre t s | c < f x}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (hu.comp measurable_subtype_coe).enorm
  have he : fibreIntegral (fun s => (hg s).toSmoothMetric) b
      ({x | c < ‖u x‖ₑ}.indicator (fun _ => (1:ℝ))) s = μ S := by
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : c < f x
    · rw [indicator_of_mem (show x.val ∈ {y | c < ‖u y‖ₑ} from hx),
        indicator_of_mem (show x ∈ S from hx), ENNReal.ofReal_one]
      rfl
    · rw [indicator_of_notMem (show x.val ∉ {y | c < ‖u y‖ₑ} from hx),
        indicator_of_notMem (show x ∉ S from hx), ENNReal.ofReal_zero]
  rw [mem_preimage,mem_preimage,he]
  change c < essSup f μ ↔ 0 < μ S
  constructor
  · intro h
    contrapose! h
    exact essSup_le_of_ae_le c (ae_iff.mpr (by simpa [S] using h))
  · intro h
    by_contra! hle
    have hb : ∀ᵐ x ∂μ, f x ≤ c := (ENNReal.ae_le_essSup f).mono fun _ he => he.trans hle
    exact h.ne' (by simpa [S] using (ae_iff.mp hb))

/-- The Borel assertion includes the essential supremum. -/
theorem measurable_size (h : Covered g b) (hu : Measurable u) (hp : 1 ≤ p) :
    Measurable (size hg b p u) := by
  rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hfin
  · apply measurable_of_Ioi
    intro c
    rw [superlevel hg b hu c]
    exact (fibre_integral (fun s => (hg s).toSmoothMetric) b h
      (measurable_const.indicator (measurableSet_lt measurable_const hu.enorm))).1 measurableSet_Ioi
  · rw [finite_formula hg b hp hfin]
    exact ENNReal.continuous_rpow_const.measurable.comp
      (fibre_integral (fun s => (hg s).toSmoothMetric) b h (hu.norm.pow_const _)).1

omit [MeasurableSpace W] [BorelSpace W] in
theorem lower_size (h : Covered g b) (hu : Continuous u) (hp : 1 ≤ p) (hfin : p < ⊤) :
    LowerSemicontinuous (size hg b p u) := by
  have hc := (Real.continuous_rpow_const (q := p.toReal) ENNReal.toReal_nonneg).comp hu.norm
  rw [finite_formula hg b hp hfin]
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
    ((fibre_integral (fun s => (hg s).toSmoothMetric) b h hc.measurable).2 hc)
    fun _ _ he => ENNReal.rpow_le_rpow he (by positivity)

omit [MeasurableSpace W] [BorelSpace W] in
theorem time_sup [Nontrivial J] (h : Covered g b) (hu : Continuous u)
    (hp : 1 ≤ p) (hfin : p < ⊤) :
    (⨆ s, size hg b p u s) = essSup (size hg b p u) (timeMeasure J) := by
  letI := time_open_pos J
  exact (essSup_eq_iSup _ (lower_size hg b h hu hp hfin)).symm

omit [T2Space M] [MeasurableSpace W] [BorelSpace W] in
/-- This needs no continuity on the other levels. An empty fibre gives zero. -/
theorem fibre_sup (s : J) (hu : Continuous (fun x : Fibre t s => u x.val)) :
    size hg b ⊤ u s = ⨆ x : Fibre t s, ‖u x.val‖ₑ := by
  letI := ((hg s).open_volume b).2
  exact essSup_eq_iSup _ hu.enorm.lowerSemicontinuous

end Curvature.SliceMeasurable
