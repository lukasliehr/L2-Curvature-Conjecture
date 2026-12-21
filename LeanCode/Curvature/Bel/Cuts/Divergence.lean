import Curvature.Bel.Region.Point
import Curvature.Geometry.RicciFrames
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compact divergence on product coordinates

The componentwise integral is computed in the product Lebesgue
measure on time and the three spatial coordinates. This works
with the product norm, without changing the differentiable structure.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

def divergence (V : ChartPoint → ChartPoint) (x : ChartPoint) : ℝ :=
  LinearMap.trace ℝ ChartPoint (fderiv ℝ V x).toLinearMap

variable {V : ChartPoint → ChartPoint} {χ : ChartPoint → ℝ} {x : ChartPoint}
    {U K : Set ChartPoint}

theorem divergence_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ ChartPoint)
    (V : ChartPoint → ChartPoint) (x : ChartPoint) :
    divergence V x = ∑ i, b.dualBasis i (fderiv ℝ V x (b i)) :=
  by simpa only [Basis.dualBasis_apply] using! Chart.traceL_eq_sum (fderiv ℝ V x) b

theorem divergence_smul (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => χ y • V y) x = χ x * divergence V x + fderiv ℝ χ x (V x) := by
  change Chart.traceL (fderiv ℝ (fun y => χ y • V y) x) =
    χ x * Chart.traceL (fderiv ℝ V x) + _
  rw [fderiv_fun_smul hχ hV,map_add,map_smul,smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ χ x).toLinearMap (V x))

theorem divergence_continuous (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ V U) :
    ContinuousOn (divergence V) U :=
  Chart.traceL.continuous.comp_continuousOn (hv.continuousOn_fderiv_of_isOpen ho (by simp))

private theorem integral_partial (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (v : ChartPoint) :
    Integrable (fun x => fderiv ℝ χ x v) volume ∧ (∫ x, fderiv ℝ χ x v) = 0 := by
  have hi := ((h.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    |>.integrable_of_hasCompactSupport (μ := volume) (hc.fderiv_apply ℝ v)
  letI : (volume : Measure ChartPoint).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hχ := h.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := χ) (v := v)
    (by simp) (by simpa using hi) (by simpa using hχ) (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable (by simp) x)
  exact ⟨hi,by simpa using he⟩

theorem divergence_compact (h : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    (∫ x, divergence V x) = 0 := by
  let b := finBasis ℝ ChartPoint
  let c := fun i => (b.dualBasis i).toContinuousLinearMap
  have hi (i) := integral_partial ((c i).contDiff.comp h) (hc.comp_left (map_zero (c i))) (b i)
  have he : divergence V = fun x => ∑ i, fderiv ℝ (c i ∘ V) x (b i) := by
    funext x
    rw [divergence_eq b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_comp _ (c i).differentiableAt (h.differentiable (by simp) x),
      ContinuousLinearMap.fderiv]
    rfl
  rw [he,integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

theorem compact_divergence (h : ContDiffOn ℝ ∞ V U) (ho : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hz : ∀ x ∉ K, V x = 0) : (∫ x in U, divergence V x) = 0 := by
  have he (x) (hx : x ∉ K) : V =ᶠ[𝓝 x] 0 :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => hz _ hy
  have hd : ContDiff ℝ ∞ V := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact h.contDiffAt (ho.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (he x (mt (@hs x) hx))
  have hc : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hk (Function.support_subset_iff'.mpr hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,divergence_compact hd hc]
  intro x hx
  rw [divergence,(he x (mt (@hs x) hx)).fderiv_eq]
  simp

end Curvature.Bel.Cuts
