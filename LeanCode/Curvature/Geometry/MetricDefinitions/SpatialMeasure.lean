import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.ChartDensity.Volume
import Curvature.Measure.Completion
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Completed metric volume and extended norms

Definition 121.1 (`st:fm183-1:spatial-norms`). The Borel volume and
its completion have different measurable spaces. The conventions below
use the completed space for restriction and only convert a finite extended
norm to the real norm of an almost-everywhere class.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature

section RiemannianVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

namespace IsRiemannian

variable (hg : IsRiemannian 𝓘(ℝ, E) g)

include hg in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chart_gram_posDef (X : MetricCoordinates 𝓘(ℝ, E) M) {y : E} (hy : y ∈ X.source) :
    (Chart.gram (X.form g y) b.toBasis).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.IsSymm.ext
    intro i j
    rw [Chart.gram_apply, Chart.gram_apply, X.form_apply, X.form_apply]
    exact hg.symm _ _ _
  · intro x hx
    rw [star_trivial, Chart.gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    apply hg.positive
    exact (map_ne_zero_iff _ (X.paramD_injective hy)).mpr
      ((map_ne_zero_iff _ b.toBasis.equivFun.symm.injective).mpr hx)

include hg in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem chart_density (X : MetricCoordinates 𝓘(ℝ, E) M) {y : E} (hy : y ∈ X.source) :
    X.density b g y = Real.sqrt (Chart.gram (X.form g y) b.toBasis).det := by
  rw [MetricCoordinates.density, metricDensity,
    abs_of_pos (hg.chart_gram_posDef b X hy).det_pos]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

/-- The measured space carrying the completed σ-algebra. -/
abbrev spatialSpace (hg : IsRiemannian 𝓘(ℝ, E) g) :=
  NullMeasurableSpace M (hg.volumeMeasure b)

/-- Intrinsic volume, completed after gluing the Borel measure. -/
abbrev spatialVolume (hg : IsRiemannian 𝓘(ℝ, E) g) : Measure (hg.spatialSpace b) :=
  (hg.volumeMeasure b).completion

theorem spatialVolume_apply (A : Set M) : hg.spatialVolume b A = hg.volumeMeasure b A :=
  (hg.volumeMeasure b).completion_apply A

theorem spatialVolume_borel {A : Set M} (hA : MeasurableSet A) :
    MeasurableSet (α := hg.spatialSpace b) A :=
  hA.nullMeasurableSet

theorem spatialVolume_empty [IsEmpty M] : hg.spatialVolume b = 0 := by
  letI : IsEmpty (hg.spatialSpace b) := inferInstanceAs (IsEmpty M)
  exact Measure.eq_zero_of_isEmpty _

end IsRiemannian
end RiemannianVolume

namespace Spatial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {f h : X → ℝ} {p : ℝ≥0∞}

open scoped Classical in
/-- Interpret a function on a measurable set as zero off that set. -/
def zeroExtend (A : Set X) (u : A → ℝ) (x : X) : ℝ :=
  if hx : x ∈ A then u ⟨x, hx⟩ else 0

omit [MeasurableSpace X] in
theorem zeroExtend_on (u : A → ℝ) (x : A) : zeroExtend A u x = u x := by
  simp [zeroExtend, x.property]

omit [MeasurableSpace X] in
theorem zeroExtend_off (u : A → ℝ) {x : X} (hx : x ∉ A) : zeroExtend A u x = 0 := by
  simp [zeroExtend, hx]

theorem measurable_zeroExtend (hA : MeasurableSet A) {u : A → ℝ} (hu : Measurable u) :
    Measurable (zeroExtend A u) := by
  classical
  exact hu.dite (g := fun _ => 0) measurable_const hA

/-- This notation accepts the entire space by choosing `A = univ`. -/
def extendedNorm (μ : Measure X) (p : ℝ≥0∞) (A : Set X) (f : X → ℝ) : ℝ≥0∞ :=
  eLpNorm f p (μ.restrict A)

theorem extendedNorm_univ (μ : Measure X) (p : ℝ≥0∞) (f : X → ℝ) :
    extendedNorm μ p univ f = eLpNorm f p μ := by simp [extendedNorm]

theorem extendedNorm_finite (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    extendedNorm μ p A f =
      (∫⁻ x in A, ENNReal.ofReal |f x| ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [extendedNorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hpt]
  simp only [Real.enorm_eq_ofReal_abs]

theorem extendedNorm_top :
    extendedNorm μ ∞ A f = essSup (fun x => ENNReal.ofReal |f x|) (μ.restrict A) := by
  simp only [extendedNorm, eLpNorm_exponent_top, eLpNormEssSup, Real.enorm_eq_ofReal_abs]

theorem extendedNorm_null (hA : μ A = 0) : extendedNorm μ p A f = 0 := by
  rw [extendedNorm, Measure.restrict_eq_zero.mpr hA, eLpNorm_measure_zero]

theorem extendedNorm_congr (he : f =ᵐ[μ.restrict A] h) :
    extendedNorm μ p A f = extendedNorm μ p A h :=
  eLpNorm_congr_ae he

theorem extendedNorm_zero_exception {N : Set X} (hN : μ N = 0) :
    extendedNorm μ p A (Nᶜ.indicator f) = extendedNorm μ p A f := by
  apply extendedNorm_congr
  apply ae_restrict_of_ae
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ Nᶜ by simpa [ae_iff] using hN] with x hx
  exact indicator_of_mem hx _

/-- A finite value gives the norm of the actual class of the zero extension. -/
theorem finite_norm_class (hA : MeasurableSet A) {u : A → ℝ} (hu : Measurable u)
    (hfin : extendedNorm μ p A (zeroExtend A u) < ⊤) :
    ∃ U : Lp ℝ p (μ.restrict A), U =ᵐ[μ.restrict A] zeroExtend A u ∧
      ‖U‖ = (extendedNorm μ p A (zeroExtend A u)).toReal := by
  have hm : MemLp (zeroExtend A u) p (μ.restrict A) :=
    ⟨(measurable_zeroExtend hA hu).aestronglyMeasurable, hfin⟩
  exact ⟨hm.toLp _, hm.coeFn_toLp, Lp.norm_toLp _ hm⟩

end Spatial
end Curvature
