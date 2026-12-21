import Curvature.Sequence.ChartSobolev.Disk
import Curvature.Sequence.ControlledCover
import Curvature.Green.Energy.Chain

/-!
# Scalar regularization of a bundle section

The derivative length in `st:fd189-1:chart-sobolev` controls the
derivative of the regularized section length without any dependence
on rank. Work in the given chart and regularize with positive t.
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

def scalar (Z : ∀ x, V x) (t : ℝ) (x : X) :=
  Real.sqrt (Green.sectionSquare Z (c.y.symm x) + t^2)

theorem scalar_eq (Z : ∀ x, V x) (t : ℝ) (x : X) :
    c.scalar Z t x = Real.sqrt (‖Z (c.y.symm x)‖^2 + t^2) := by
  rw [scalar,Green.sectionSquare,real_inner_self_eq_norm_sq]

include ht in
theorem scalar_range (Z : ∀ x, V x) (x : X) :
    ‖Z (c.y.symm x)‖ ≤ c.scalar Z t x ∧ c.scalar Z t x ≤ ‖Z (c.y.symm x)‖ + t := by
  rw [c.scalar_eq]
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (norm_nonneg (Z (c.y.symm x))) ht.le]⟩⟩

theorem metric_dual {x : X} (hx : x ∈ ball 0 24) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ,ℝ) 1 u) :
    ‖classicalGradient (u ∘ c.y.symm) x‖ ≤ r * scale *
      Green.covectorLength g (mvfderiv I u) (c.y.symm x) := by
  have hh := c.target (ball_subset_closedBall hx)
  have he : classicalGradient (u ∘ c.y.symm) x = Green.entries c.y (mvfderiv I u) x := by
    refine PiLp.ext fun i => ?_
    have hd := (contMDiffAt_symm_of_mem_maximalAtlas c.chart hh).mdifferentiableAt (by simp)
    have h := mfderiv_comp x (hu.mdifferentiable one_ne_zero _) hd
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h (Sobolev.axis i)
  rw [he,Green.covectorLength,Green.Comparison.covector_identity hg c.chart hh]
  exact c.covector_bound hx _

include hZ

omit [FiniteDimensional ℝ B] [ContMDiffVectorBundle ∞ B V I] in
theorem square_chart : ContDiffOn ℝ 1 (Green.sectionSquare Z ∘ c.y.symm) (ball 0 24) := by
  have hu : ContMDiff I 𝓘(ℝ,ℝ) 1 (Green.sectionSquare Z) :=
    ContMDiff.inner_bundle (b := id) (v := Z) (w := Z) hZ hZ
  exact contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn
    (((contMDiffOn_symm_of_mem_maximalAtlas c.chart).of_le (by simp)).mono
      (ball_subset_closedBall.trans c.target)))

include ht in
omit [FiniteDimensional ℝ B] [ContMDiffVectorBundle ∞ B V I] in
theorem scalar_regular : ContDiffOn ℝ 1 (c.scalar Z t) (ball 0 24) := by
  refine ((c.square_chart hZ).add (contDiffOn_const (c := t^2))).sqrt ?_
  intro x _
  simp only [Function.comp_apply,Green.sectionSquare,real_inner_self_eq_norm_sq]
  positivity

variable [SecondCountableTopology M]
include hm

theorem square_chart_bound {x : X} (hx : x ∈ ball 0 24) :
    ‖classicalGradient (Green.sectionSquare Z ∘ c.y.symm) x‖ ≤
      r * scale * (2 * ‖Z (c.y.symm x)‖ * Green.derivativeLength hg D Z (c.y.symm x)) := by
  have hu : ContMDiff I 𝓘(ℝ,ℝ) 1 (Green.sectionSquare Z) :=
    ContMDiff.inner_bundle (b := id) (v := Z) (w := Z) hZ hZ
  refine (c.metric_dual hx hu).trans (mul_le_mul_of_nonneg_left ?_
    (mul_pos c.radius.1 scale_pos).le)
  let y := c.y.symm x
  have hc : Green.covectorLength g (mvfderiv I (Green.sectionSquare Z)) y =
      ‖d hg (frame hg) (Green.sectionSquare Z) y‖ := by
    rw [Green.covectorLength_eq hg,d_norm]
    rfl
  rw [hc]
  have hn : 0 ≤ Green.derivativeLength hg D Z y := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) hn)
  rw [mul_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact COne.square_bound hZ hg hm y

include ht in
theorem scalar_derivative {x : X} (hx : x ∈ ball 0 24) :
    ‖classicalGradient (c.scalar Z t) x‖ ≤ r * scale * Green.derivativeLength hg D Z (c.y.symm x) := by
  let f := Green.sectionSquare Z ∘ c.y.symm
  have hd : DifferentiableAt ℝ f x :=
    ((c.square_chart hZ).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hp : 0 < f x + t^2 := by
    simp only [f,Function.comp_apply,Green.sectionSquare,real_inner_self_eq_norm_sq]
    positivity
  have he : classicalGradient (c.scalar Z t) x =
      (1 / (2 * c.scalar Z t x)) • classicalGradient f x := by
    refine PiLp.ext fun i => ?_
    change fderiv ℝ (fun y => Real.sqrt (f y + t^2)) x (Sobolev.axis i) = _
    rw [fderiv_sqrt (hd.add_const _) hp.ne',fderiv_add_const]
    rfl
  have hv : 0 < c.scalar Z t x := Real.sqrt_pos.mpr hp
  have hn : 0 ≤ Green.derivativeLength hg D Z (c.y.symm x) := Real.sqrt_nonneg _
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_le_iff₀ (by positivity)]
  apply (c.square_chart_bound hm hZ hx).trans
  rw [show 2 * c.scalar Z t x * (r * scale * Green.derivativeLength hg D Z (c.y.symm x)) =
    r * scale * (2 * c.scalar Z t x * Green.derivativeLength hg D Z (c.y.symm x)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.scalar_range ht Z x).1
      (by norm_num)) hn) (mul_pos c.radius.1 scale_pos).le

end Curvature.Sequence.CoverChart
