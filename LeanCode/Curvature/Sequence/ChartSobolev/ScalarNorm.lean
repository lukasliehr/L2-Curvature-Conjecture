import Curvature.Sequence.ChartSobolev.Regularized
import Curvature.Sequence.ChartSobolev.Transfer

/-!
# Norms of the regularized section in the chart

For `st:fd189-1:chart-sobolev` separate the error from the positive
regularization on the Euclidean disk. Its norm is a constant times
the regularization parameter, independently of the section.
-/

open Filter MeasureTheory Metric Set Bundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.CoverChart
open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {p : M} {r : ℝ}
    (c : CoverChart hg p r)

open FiberBundle
open scoped RealInnerProductSpace
open Hilbert Hilbert.ManifoldEnergy

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}
    (hm : D.IsMetricCompatible)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z)) {t : ℝ} (ht : 0 < t)
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local notation "W" => hg.spatialBall p (4*r)

variable (hd : Current.SmoothConnection D)


def error (q : ℝ≥0∞) := eLpNorm (fun _ : X => (1:ℝ)) q diskMeasure

theorem error_finite (q : ℝ≥0∞) : error q ≠ ⊤ :=
  (disk_mem (f := fun _ => (1:ℝ)) continuousOn_const q).2.ne

include hZ ht

omit [FiniteDimensional ℝ B] [ContMDiffVectorBundle ∞ B V I] in
theorem value_norm {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (c.scalar Z t) q diskMeasure ≤
      down r q * hg.scalarLp b₀ q W (fun x => ‖Z x‖) + ENNReal.ofReal t * error q := by
  let f := fun y => ‖Z (c.y.symm y)‖
  have hc := COne.section_length_continuous hZ
  have hv : ContinuousOn f disk :=
    hc.comp_continuousOn (c.y.continuousOn_symm.mono c.disk_subset)
  have he (y) : ‖c.scalar Z t y‖ ≤ f y + t :=
    (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (c.scalar_range ht Z y).2
  have hl := eLpNorm_mono_ae_real (p := q) (μ := diskMeasure) (Eventually.of_forall he)
  refine hl.trans ((eLpNorm_add_le (hv.aestronglyMeasurable measurableSet_ball)
    (aestronglyMeasurable_const (b := t)) hq).trans ?_)
  refine add_le_add (c.larger_ball hc q) ?_
  unfold error
  rw [← Real.enorm_of_nonneg ht.le,← eLpNorm_const_smul]
  simp [Pi.smul_def,diskMeasure]

include hd hm

theorem derivative_norm (q : ℝ≥0∞) :
    eLpNorm (classicalGradient (c.scalar Z t)) q diskMeasure ≤
      ENNReal.ofReal (r * scale) * (down r q * hg.scalarLp b₀ q W (Green.derivativeLength hg D Z)) := by
  have he : ∀ᵐ x ∂diskMeasure, ‖classicalGradient (c.scalar Z t) x‖ ≤
      r * scale * ‖(Green.derivativeLength hg D Z ∘ c.y.symm) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply (c.scalar_derivative hm hZ ht (ball_subset_ball (by norm_num : (2:ℝ) ≤ 24) hx)).trans
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_pos c.radius.1 scale_pos).le
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he q).trans
    (mul_le_mul_right (c.larger_ball (COne.length_continuous hZ hg hd) q) _)

theorem disk_size_bound {q : ℝ≥0∞} (hq : 1 ≤ q) :
    diskSize q (c.scalar Z t) ≤
      down r q * (hg.scalarLp b₀ q W (fun x => ‖Z x‖) +
        ENNReal.ofReal (r * scale) * hg.scalarLp b₀ q W (Green.derivativeLength hg D Z)) +
        ENNReal.ofReal t * error q := by
  exact (add_le_add (c.value_norm hZ ht hq) (c.derivative_norm hm hZ ht hd q)).trans_eq (by ring)

end Curvature.Sequence.CoverChart
