import Curvature.Weighted.Elliptic.Comparison.Charts
import Curvature.Weighted.Elliptic.Measure

/-!
# Measurability of intrinsic lengths from measurable charts

For `st:fm016-2:weighted-source` no continuity of tensor components
is available. Express the finite contraction in each chart using its
continuous Gram coefficients and the measurable representatives.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ,X)
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ


open Atlas
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {a b : ℕ}

theorem tensorNorm_measurable (hg : IsRiemannian I g)
    {T : Tensor.Field X M a b} (hT : MeasTensor T) :
    AEStronglyMeasurable (fun p => hg.tensorNorm (T p)) (Harmonic.volumeMeasure hg) := by
  apply measurable_of_charts hg
  intro c hc
  let G (x : X) := Chart.gram (coefficients c g x) Initial.basis
  let B (i j : Tensor.Index (Fin 3) a b) (x : X) :=
    (∏ k, G x (i.1 k) (j.1 k)) * ∏ k, (G x)⁻¹ (i.2 k) (j.2 k)
  have he (i j) : ContinuousOn (fun x => G x i j) c.target := by
    simp only [G,Chart.gram_apply]
    exact ((hg.chart_metric hc).smooth.continuousOn.clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hb (i j) : ContinuousOn (B i j) c.target :=
    (continuousOn_finsetProd _ fun _ _ => he _ _).mul
      (continuousOn_finsetProd _ fun _ _ =>
        ((hg.chart_metric hc).smooth_inverse_entry Initial.basis _ _).continuousOn)
  have ht (i : Tensor.Index (Fin 3) a b) :
      AEStronglyMeasurable (fun x => components c T x i) (volume.restrict c.target) :=
    (EuclideanSpace.proj i : Components a b →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (hT c hc)
  let F (x : X) := ∑ i, ∑ j, components c T x i * components c T x j * B i j x
  have hf : AEStronglyMeasurable F (volume.restrict c.target) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        ((ht i).mul (ht j)).mul ((hb i j).aestronglyMeasurable c.open_target.measurableSet)
  refine (Real.continuous_sqrt.comp_aestronglyMeasurable hf).congr ?_
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
  obtain ⟨p,hp,rfl⟩ := c.surjOn hx
  rw [Function.comp_apply,c.left_inv hp,IsRiemannian.tensorNorm,Tensor.metricNorm,
    Tensor.metricPair_components (coordinateBasis hc hp Initial.basis) (hg.flat p) (hg.symm p)]
  simp only [F,B,G,components_apply hc hp,hg.gram_in_chart hc hp Initial.basis]

end Curvature.Weighted.Elliptic
