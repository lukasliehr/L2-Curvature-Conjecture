import Curvature.Connection.Buffer.Window
import Curvature.Coulomb.Data.Frames
import Curvature.Geometry.Optical.Smooth
import Curvature.Introduction.Development.LeafEstimates
import Curvature.Introduction.Development.PhysicalLow.Assembly
import Curvature.Measure.SliceMeasurable.Interval

/-!
# The geometric window size of a leaf

Definition `st:fm198-1:physical-data`, item (2), and its time norms. On a leaf of a normalized
maximal development the geometric window size is the sum of eleven extended norms of the spacetime
curvature, the second form k and the slice gradient `a_n` of `log n`, for the leaf volume. The
seven pointwise lengths are continuous. Hence the essential suprema are suprema, and the completed
volume gives the same norms.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

open Harmonic (X volumeMeasure)
open Temporal (Leaf)

local notation "S₃" => 𝓘(ℝ,X)

namespace Terminal

/-- The norm of `C^r([a,b];Y)`, the sum of the suprema of the norm time derivatives through order
r. The derivatives are taken within the interval. -/
def timeNorm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : ℝ) (r : ℕ) (y : ℝ → Y) :
    ℝ≥0∞ := ∑ j ∈ Finset.range (r+1), ⨆ t ∈ Icc a b, ‖iteratedDerivWithin j y (Icc a b) t‖ₑ

/-- The norm of a path of class `C^r` on a compact interval of positive length is finite. -/
theorem timeNorm_finite {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ} {r : ℕ}
    {y : ℝ → Y} (hab : a < b) (h : Connection.Buffer.Path a b r y) : timeNorm a b r y < ⊤ := by
  rw [Connection.Buffer.Path,if_neg hab.ne] at h
  refine ENNReal.sum_lt_top.mpr fun j hj => ?_
  have hc := h.continuousOn_iteratedDerivWithin (m := j)
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (uniqueDiffOn_Icc hab)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup₂_le fun t ht => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC t ht)

end Terminal

namespace Development

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (s : J)

/-- The field `n k` on a leaf. -/
def lapseSecond : BilinearField 𝓘(ℝ,X) (Leaf J.toDomain t s) :=
  fun p => lapse I g t p.val • (d.space.spacelike s).k p

/-- The length of `D^j𝐑` for the observer metric `h_N = 𝐠 + 2𝐠(N,·)⊗𝐠(N,·)` in every slot. -/
def jetLength (j : ℕ) : Leaf J.toDomain t s → ℝ :=
  d.space.observerLength s (d.space.curvatureJet s j)

/-- The length of `∇k`. -/
def secondDerivativeLength (p : Leaf J.toDomain t s) : ℝ :=
  (d.space.slab.slice_metric s).tensorNorm (Tensor.covariantDerivative Initial.basis
    (d.space.slab.slice_metric s).toSmoothMetric (Tensor.ofFormField (d.space.spacelike s).k) p)

/-- The length of `∇a_n` for the slice gradient `a_n = ∇ log n`. -/
def accelerationDerivativeLength : Leaf J.toDomain t s → ℝ :=
  Coulomb.derivativeLength (d.space.slab.slice_metric s) (d.logGradient s)

/-- The length of `∇(nk)`. -/
def lapseSecondLength (p : Leaf J.toDomain t s) : ℝ :=
  (d.space.slab.slice_metric s).tensorNorm (Tensor.covariantDerivative Initial.basis
    (d.space.slab.slice_metric s).toSmoothMetric (Tensor.ofFormField (d.lapseSecond s)) p)

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] Temporal.Space.leaf_countable

/-- **Definition** `st:fm198-1:physical-data`, item (2). The geometric window size of the leaf at
the time s, an element of `[0,∞]`. -/
def geometricSize : ℝ≥0∞ :=
  eLpNorm (d.jetLength s 0) 2 (d.volume s) + eLpNorm (d.jetLength s 0) 3 (d.volume s) +
    eLpNorm (d.jetLength s 0) 6 (d.volume s) + eLpNorm (d.jetLength s 1) 2 (d.volume s) +
    eLpNorm (d.secondLength s) ⊤ (d.volume s) + eLpNorm (d.secondLength s) 2 (d.volume s) +
    eLpNorm (d.secondLength s) 6 (d.volume s) +
    eLpNorm (d.secondDerivativeLength s) 2 (d.volume s) +
    eLpNorm (d.logGradientLength s) ⊤ (d.volume s) +
    eLpNorm (d.accelerationDerivativeLength s) 3 (d.volume s) +
    eLpNorm (d.lapseSecondLength s) 3 (d.volume s)

/-- The intrinsic size `P_q` of the leaf with its induced metric and second form. -/
def leafSize (q : ℕ) : ℝ≥0∞ := (d.datum s).P q

omit [MeasurableSpace M] [BorelSpace M] in
/-- The summands of `P_q` are the extended square roots of the volume integrals of the squared
lengths of `∇^j Ric` and `∇^{j+1}k`, `j ≤ q`. -/
theorem leafSize_formula (q : ℕ) : d.leafSize s q = ∑ j ∈ Finset.range (q+1),
    ((∫⁻ p, ENNReal.ofReal ((d.datum s).metric.tensorNorm
        ((d.datum s).metric.ricciJetTensor j p) ^ 2) ∂volumeMeasure (d.datum s).metric) ^ (1/2:ℝ) +
      (∫⁻ p, ENNReal.ofReal ((d.datum s).metric.tensorNorm ((d.datum s).metric.covJets
        (d.datum s).k_regular.coarea (j+1) p) ^ 2) ∂volumeMeasure (d.datum s).metric) ^
          (1/2:ℝ)) := by
  rw [leafSize,MaximalData.P,IsRiemannian.intrinsicSize]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsRiemannian.intrinsicTerm,IsRiemannian.tensorL2_formula,IsRiemannian.tensorL2_formula]

omit [MeasurableSpace M] [BorelSpace M] in
theorem lapseSecond_regular :
    Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (d.lapseSecond s)) univ := by
  refine (Tensor.regularOn_ofFormField_iff _).mpr fun χ hχ i j => ?_
  have hk := (Tensor.regularOn_ofFormField_iff _).mp
    ((d.maximal_vacuum s).k_smooth Initial.basis) χ hχ i j
  have hn : ContDiffOn ℝ ∞ (fun y => d.leafLapse s (χ.symm y)) χ.target :=
    contMDiffOn_iff_contDiffOn.mp ((d.lapse_smooth s).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  exact hn.mul hk

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise lengths in the geometric window size are continuous. -/
theorem lengths_continuous : (∀ j, Continuous (d.jetLength s j)) ∧
    Continuous (d.secondLength s) ∧ Continuous (d.secondDerivativeLength s) ∧
    Continuous (d.logGradientLength s) ∧ Continuous (d.accelerationDerivativeLength s) ∧
    Continuous (d.lapseSecondLength s) := by
  let γ := d.space.slab.slice_metric s
  have hl : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (Real.log ∘ d.leafLapse s) := fun p =>
    (Real.contDiffAt_log.mpr (d.leafLapse_positive s p).ne').comp_contMDiffAt (d.lapse_smooth s p)
  have hD {A : Tensor.Field X (Leaf J.toDomain t s) 0 2}
      (h : Tensor.RegularOn Initial.basis ∞ A univ) : Continuous fun p => γ.tensorNorm
        (Tensor.covariantDerivative Initial.basis γ.toSmoothMetric A p) :=
    γ.continuous_covariantNorm Initial.basis
      (Tensor.smooth_covariantDerivative γ.toSmoothMetric isOpen_univ h)
  refine ⟨(d.maximal_vacuum s).continuous_WLength,(d.maximal_vacuum s).continuous_kLength,
    hD ((d.maximal_vacuum s).k_smooth _),?_,?_,hD (d.lapseSecond_regular s)⟩
  · rw [d.logGradientLength_eq]
    exact γ.continuous_differentialNorm (hl.of_le (by simp))
  · have ha := Optical.smooth_gradient γ.toSmoothMetric isOpen_univ hl.contMDiffOn
    have he : d.accelerationDerivativeLength s = Coulomb.length γ
        (Coulomb.cov γ.toSmoothMetric (Coulomb.lower _ (d.logGradient s))) :=
      funext fun p => (Coulomb.length_cov_lower γ ha p).symm
    rw [he]
    exact ((Coulomb.lower_smooth γ ha).derivative γ.toSmoothMetric).length_continuous γ

/-- For a continuous length the essential supremum for the leaf volume is the supremum. -/
theorem sup_eq {f : Leaf J.toDomain t s → ℝ} (hf : Continuous f) :
    eLpNorm f ⊤ (d.volume s) = ⨆ p, ‖f p‖ₑ := by
  haveI : (d.volume s).IsOpenPosMeasure := ⟨fun _ ho hn => (Coarea.volume_open_pos
    (EuclideanSpace.basisFun (Fin 3) ℝ) (d.space.slab.slice_metric s) ho hn).ne'⟩
  rw [eLpNorm_exponent_top,eLpNormEssSup]
  exact SliceMeasurable.essSup_eq_iSup _ hf.enorm.lowerSemicontinuous

/-- The completion of the leaf volume gives the same norms. -/
theorem norm_completed {f : Leaf J.toDomain t s → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (α := NullMeasurableSpace (Leaf J.toDomain t s) (d.volume s)) f p
      (d.volume s).completion = eLpNorm f p (d.volume s) :=
  eLpNorm_completion_eq hf.aestronglyMeasurable p

end Development

end Curvature
