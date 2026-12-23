import Curvature.Measure.CoordinateDensity.Cartesian
import Curvature.Measure.SliceBounds

/-!
# Slice norms of a continuous function on a closed product

Lemma `st:fd154-4:slice-norms`. For a finite exponent the slice norm is lower semicontinuous in
time by Fatou. At exponent `∞` a positive continuous density charges every open set, so the slice
norm is the ordinary supremum, again lower semicontinuous in time. A lower semicontinuous function
on a closed interval of positive length has equal supremum and essential supremum.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ProductSlab

local notation "X" => EuclideanSpace ℝ (Fin 3)

section Density

variable {T W : Type*} [TopologicalSpace T] [NormedAddCommGroup W]

/-- The slice norm at time t for the density J, with values in `[0,∞]`. -/
def densityNorm (J : T × X → ℝ) (p : ℝ≥0∞) (v : T × X → W) (t : T) : ℝ≥0∞ :=
  eLpNorm (fun x => v (t,x)) p (volume.withDensity fun x => ENNReal.ofReal (J (t,x)))

/-- A positive continuous density charges every nonempty open set. -/
theorem density_open {J : X → ℝ} (hJ : Continuous J) (hp : ∀ x, 0 < J x) :
    (volume.withDensity fun x => ENNReal.ofReal (J x)).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' hJ.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')).isOpenPosMeasure

variable {J : T × X → ℝ} {v : T × X → W}

/-- At exponent `∞` the slice norm is the supremum over the slice. -/
theorem densityNorm_top (hJ : Continuous J) (hp : ∀ z, 0 < J z) (hv : Continuous v) (t : T) :
    densityNorm J ⊤ v t = ⨆ x, ‖v (t,x)‖ₑ := by
  have hs : Continuous fun x : X => (t,x) := by fun_prop
  haveI : (volume.withDensity fun x => ENNReal.ofReal (J (t,x))).IsOpenPosMeasure :=
    density_open (J := fun x => J (t,x)) (hJ.comp hs) fun x => hp (t,x)
  rw [densityNorm,eLpNorm_exponent_top]
  exact SliceMeasurable.essSup_eq_iSup _ (hv.comp hs).enorm.lowerSemicontinuous

end Density

variable {a b : ℝ} {W : Type*} [NormedAddCommGroup W]

theorem densityNorm_regular {J : Icc a b × X → ℝ} (hJ : Continuous J) (hJ₀ : ∀ z, 0 < J z)
    {v : Icc a b × X → W} (hv : Continuous v) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    LowerSemicontinuous (densityNorm J p v) := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [funext (densityNorm_top hJ hJ₀ hv)]
    exact lowerSemicontinuous_iSup fun x =>
      (hv.comp (f := fun t : Icc a b => (t,x)) (by fun_prop)).enorm.lowerSemicontinuous
  · have h := (SliceBounds.size_regular hJ hv.norm (p := p.toReal)
      ((ENNReal.toReal_one ▸ ENNReal.toReal_mono hp' hp : (1:ℝ) ≤ _))).2
    refine Eq.mp (congrArg _ (funext fun t => ?_)) h
    rw [SliceBounds.size,ENNReal.ofReal_toReal hp',densityNorm]
    exact eLpNorm_norm _

/-- The time suprema agree for any positive continuous density. The measure
`volume.comap Subtype.val` is Lebesgue measure on the closed interval and `SliceBounds.dt a b` is
Lebesgue measure on the open interval, both on the closed interval as a subtype. -/
theorem density_norms (hab : a < b) {J : Icc a b × X → ℝ} (hJ : Continuous J)
    (hJ₀ : ∀ z, 0 < J z) {v : Icc a b × X → W} (hv : Continuous v) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Measurable (densityNorm J p v) ∧
    (⨆ t, densityNorm J p v t) = essSup (densityNorm J p v) (volume.comap Subtype.val) ∧
    essSup (densityNorm J p v) (volume.comap Subtype.val) =
      essSup (densityNorm J p v) (SliceBounds.dt a b) := by
  have h := densityNorm_regular hJ hJ₀ hv hp
  rw [← SliceBounds.dt_eq]
  exact ⟨h.measurable,SliceBounds.time_sup hab h,rfl⟩

section Metric

local notation "S₃" => 𝓘(ℝ,X)

variable {g : Icc a b → BilinearField S₃ X} (hg : ∀ t, IsRiemannian S₃ (g t))

/-- The norm on the slice at time t for the volume of the metric `g t`. -/
def metricNorm (p : ℝ≥0∞) (v : Icc a b × X → W) (t : Icc a b) : ℝ≥0∞ :=
  eLpNorm (fun x => v (t,x)) p ((hg t).volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ))

theorem metricNorm_eq (p : ℝ≥0∞) (v : Icc a b × X → W) :
    metricNorm hg p v =
      densityNorm (fun z => CoordinateDensity.density (d := 3) (g z.1) z.2) p v := by
  funext t
  rw [metricNorm,CoordinateDensity.volume_eq (d := 3) (hg t)]
  rfl

include hg in
theorem density_positive (t : Icc a b) (x : X) :
    0 < CoordinateDensity.density (d := 3) (g t) x := by
  rw [CoordinateDensity.density_eq (hg t)]
  exact metricDensity_pos _ ((hg t).toSmoothMetric.invertible x)

theorem density_joint (hc : Continuous fun z : Icc a b × X =>
    CoordinateDensity.form (d := 3) (g z.1) z.2) :
    Continuous fun z : Icc a b × X => CoordinateDensity.density (d := 3) (g z.1) z.2 := by
  refine Real.continuous_sqrt.comp ?_
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (hc.clm_apply continuous_const).clm_apply continuous_const

/-- **Lemma** `st:fd154-4:slice-norms`. Only the continuity of the family of metrics is used. The
slice norms are Borel, their supremum is the essential supremum on the closed and on the open
interval, and at exponent `∞` each of them is the ordinary supremum over the leaf. -/
theorem slice_norms (hab : a < b) (hc : Continuous fun z : Icc a b × X =>
    CoordinateDensity.form (d := 3) (g z.1) z.2) {v : Icc a b × X → W} (hv : Continuous v)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Measurable (metricNorm hg p v) ∧
    (⨆ t, metricNorm hg p v t) = essSup (metricNorm hg p v) (volume.comap Subtype.val) ∧
    essSup (metricNorm hg p v) (volume.comap Subtype.val) =
      essSup (metricNorm hg p v) (SliceBounds.dt a b) ∧
    ∀ t, metricNorm hg ⊤ v t = ⨆ x, ‖v (t,x)‖ₑ := by
  have hp₀ (z : Icc a b × X) := density_positive hg z.1 z.2
  rw [metricNorm_eq,metricNorm_eq]
  obtain ⟨h₁,h₂,h₃⟩ := density_norms hab (density_joint hc) hp₀ hv hp
  exact ⟨h₁,h₂,h₃,densityNorm_top (density_joint hc) hp₀ hv⟩

end Metric

end Curvature.ProductSlab
