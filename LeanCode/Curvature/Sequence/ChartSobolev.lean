import Curvature.Sequence.ChartSobolev.ScalarNorm
import Curvature.Sequence.ChartSobolev.Scale

/-!
# Two bundle estimates on the same chart ball

For `st:fd189-1:chart-sobolev` pass to the limit in an upper bound
with a fixed left side. The estimates use the extended norms on the
completed volume. The same numerical constant works in every rank
and for every metric-compatible connection.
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


theorem remove_error {A C L : ℝ≥0∞} (q : ℝ≥0∞) (hC : C ≠ ⊤)
    (h : ∀ t : ℝ, 0 < t → L ≤ C * (A + ENNReal.ofReal t * error q)) :
    L ≤ C * A := by
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt (x := 0)
      (s := Ioi 0)).tendsto
  have hu := ENNReal.Tendsto.mul ht (Or.inr (error_finite q))
    (tendsto_const_nhds (x := error q)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hu
  have hv := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := A)).add hu) (Or.inr hC)
  rw [add_zero] at hv
  apply ge_of_tendsto hv
  filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

include c hd hm hZ

theorem chart_sobolev :
    hg.scalarLp b₀ 6 (hg.spatialBall p r) (fun x => ‖Z x‖) ≤ ENNReal.ofReal S *
      (hg.scalarLp b₀ 2 W (Green.derivativeLength hg D Z) +
        ENNReal.ofReal r⁻¹ * hg.scalarLp b₀ 2 W (fun x => ‖Z x‖)) := by
  refine le_trans ?_ (scaled_two c.radius.1 _ _)
  rw [mul_assoc (up r 6 * constant₂)]
  have hb : up r 6 ≠ ⊤ := by rw [up_six c.radius.1]; exact ENNReal.ofReal_ne_top
  refine remove_error 2 (ENNReal.mul_ne_top hb constant₂_finite) ?_
  intro t ht
  have he : eLpNorm ((fun x => ‖Z x‖) ∘ c.y.symm) 6 diskMeasure ≤
      eLpNorm (c.scalar Z t) 6 diskMeasure := by
    apply eLpNorm_mono
    intro x
    rw [Function.comp_apply,norm_norm]
    exact (c.scalar_range ht Z x).1.trans (le_abs_self _)
  apply (c.smaller_ball (COne.section_length_continuous hZ) 6).trans
  rw [mul_assoc]
  exact mul_le_mul_right (he.trans ((disk_sobolev (c.scalar_regular hZ ht)).trans
    (mul_le_mul_right (c.disk_size_bound hm hZ ht hd (by norm_num : (1:ℝ≥0∞) ≤ 2)) _))) _

theorem chart_morrey :
    (⨆ x ∈ hg.spatialBall p r, ‖Z x‖ₑ) ≤ ENNReal.ofReal S *
      (ENNReal.ofReal (r ^ (-(1/2:ℝ))) * hg.scalarLp b₀ 6 W (fun x => ‖Z x‖) +
       ENNReal.ofReal (r ^ (1/2:ℝ)) * hg.scalarLp b₀ 6 W (Green.derivativeLength hg D Z)) := by
  refine le_trans ?_ (scaled_six c.radius.1 _ _)
  rw [mul_assoc constant₆]
  refine remove_error 6 constant₆_finite ?_
  intro t ht
  refine iSup₂_le fun x hx => ?_
  have hy := c.at_two.1 hx
  have he : ‖Z x‖ₑ ≤ ‖c.scalar Z t (c.y x)‖ₑ := by
    have hh := (c.scalar_range ht Z (c.y x)).1
    rw [c.y.left_inv hy.1] at hh
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hh.trans (le_abs_self _))
  exact he.trans ((disk_morrey (c.scalar_regular hZ ht) _ hy.2).trans
    (mul_le_mul_right (c.disk_size_bound hm hZ ht hd (by norm_num : (1:ℝ≥0∞) ≤ 6)) _))

omit hd hm hZ in
theorem local_bounds : LocalBounds hg r S p := by
  intro B _ _ _ V _ _ _ _ _ _ _ D hd hm Z hZ
  exact ⟨c.chart_sobolev hm hZ hd,c.chart_morrey hm hZ hd⟩

end Curvature.Sequence.CoverChart
