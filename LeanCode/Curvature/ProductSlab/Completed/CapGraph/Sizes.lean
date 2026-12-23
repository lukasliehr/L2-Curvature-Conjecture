import Curvature.ProductSlab.Completion
import Curvature.Restart.Completed.Spaces.Realizations

/-!
# The geometric norms of the completed graph space on one slice

For `st:fb179-1:cap-graph`. On a slice with the metric g the sizes `Z(v) = ‖dv‖_{L²(g)}` and
`D_g(v,w) = ‖∇²v‖_{L²(g)} + ‖dw‖_{L²(g)}` are seminorms which are continuous on the completed graph
space. The Hessian lengths are compared pointwise in an orthonormal frame.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open _root_.Curvature.Sobolev (axis)
open Restart.Completed

variable {g : Space → Form Space} {Λ L : ℝ} {θ : Ioc (0:ℝ) 1}

/-- The length of tensors of rank two satisfies the triangle inequality. -/
theorem length₂_triangle {B : Form Space} (hB : Positive B) (A C : Space →L[ℝ] Space →L[ℝ] ℂ) :
    length₂ B (A + C) ≤ length₂ B A + length₂ B C := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  have he (a c : Fin 3) : B (b a) (b c) = if a = c then 1 else 0 := hb a c
  rw [← norm_frameArr he,← norm_frameArr he,← norm_frameArr he,frameArr_add]
  exact norm_add_le _ _

theorem slice_length₂ (hG : SliceMetric g Λ L) {μ : Measure Space}
    {A : Space → Space →L[ℝ] Space →L[ℝ] ℂ} (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun x => length₂ (g x) (A x)) μ := by
  have hi (i j : Fin 3) : AEStronglyMeasurable (fun x => inv (g x) i j) μ :=
    (continuousOn_univ.mp
      (smooth_inv hG.positive.toIsMetricOn i j).continuousOn).aestronglyMeasurable
  have ha (i j : Fin 3) : AEStronglyMeasurable (fun x => A x (axis i) (axis j)) μ :=
    (ContinuousLinearMap.apply ℝ ℂ (axis j)).continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ (Space →L[ℝ] ℂ) (axis i)).continuous.comp_aestronglyMeasurable
        hA)
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hi a b).mul ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hi i j).mul ((ha a i).inner (ha b j))

theorem leafHessian_sub_ae (u v : Graph θ) : leafHessian g (u - v) =ᵐ[volume]
    fun x => leafHessian g u x - leafHessian g v x := by
  filter_upwards [pathArray_sub (g := fun _ => g) (e := fun _ _ => axis) 0 u v] with x hx
  simp only [pathArray,frameArr_axis] at hx
  exact (arrE₂ 3 ℂ).injective
    (hx.trans (map_sub (arrE₂ 3 ℂ) (leafHessian g u x) (leafHessian g v x)).symm)

theorem real_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v w : α → ℝ}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (h : ∀ᵐ x ∂μ, |u x| ≤ v x + w x) : eLpNorm u 2 μ ≤ eLpNorm v 2 μ + eLpNorm w 2 μ := by
  have h₁ : eLpNorm u 2 μ ≤ eLpNorm (v + w) 2 μ := eLpNorm_mono_ae (by
    filter_upwards [h] with x hx using hx.trans (le_abs_self _))
  exact h₁.trans (eLpNorm_add_le hv hw one_le_two)

section Seminorms

variable (hG : SliceMetric g Λ L)
include hG

theorem slice_sizeZ_triangle (u v : HomOne) : sizeZ g u ≤ sizeZ g v + sizeZ g (u - v) :=
  gradientSize_triangle hG.elliptic hG.positive.toIsMetricOn u v

theorem slice_sizeZ_continuous : Continuous (sizeZ g) :=
  gradientSize_continuous hG.elliptic hG.positive.toIsMetricOn

theorem slice_sizeZ_top (u : HomOne) : sizeZ g u ≠ ⊤ :=
  ((gradientSize_equiv hG.elliptic u).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)).ne

theorem slice_sizeTwo_triangle (u v : Graph θ) :
    sizeTwo g u ≤ sizeTwo g v + sizeTwo g (u - v) := by
  have h₁ := slice_sizeZ_triangle hG (Graph.velocity u) (Graph.velocity v)
  rw [← map_sub] at h₁
  have hm (w : Graph θ) : AEStronglyMeasurable (fun x => length₂ (g x) (leafHessian g w x))
      (leafVolume g) := slice_length₂ hG ((leafHessian_mem hG w).1.mono_ac leafVolume_ac)
  have h₂ : eLpNorm (fun x => length₂ (g x) (leafHessian g u x)) 2 (leafVolume g) ≤
      eLpNorm (fun x => length₂ (g x) (leafHessian g v x)) 2 (leafVolume g) +
        eLpNorm (fun x => length₂ (g x) (leafHessian g (u - v) x)) 2 (leafVolume g) := by
    refine real_triangle (hm v) (hm (u - v)) ?_
    filter_upwards [leafVolume_ac.ae_le (leafHessian_sub_ae (g := g) u v)] with x hx
    have he : leafHessian g u x = leafHessian g v x + leafHessian g (u - v) x := by
      rw [hx]
      exact (add_sub_cancel (leafHessian g v x) (leafHessian g u x)).symm
    rw [abs_of_nonneg (show 0 ≤ length₂ (g x) _ from Real.sqrt_nonneg _),he]
    exact length₂_triangle (hG.elliptic x).positive _ _
  exact (add_le_add h₂ h₁).trans_eq (add_add_add_comm _ _ _ _)

theorem slice_sizeTwo_le (u : Graph θ) :
    sizeTwo g u ≤ ENNReal.ofReal (graphConstant Λ * (1 + L)) * ‖u‖ₑ := by
  have h := (graph_equivalence hG u).1
  rw [ofReal_norm] at h
  exact le_self_add.trans h

theorem slice_sizeTwo_top (u : Graph θ) : sizeTwo g u ≠ ⊤ :=
  ((slice_sizeTwo_le hG u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)).ne

theorem slice_sizeTwo_continuous : Continuous (sizeTwo (η := θ) g) :=
  continuous_of_le_add_edist (ENNReal.ofReal (graphConstant Λ * (1 + L))) ENNReal.ofReal_ne_top
    fun u v => (slice_sizeTwo_triangle hG u v).trans (add_le_add_right (by
      rw [edist_eq_enorm_sub]
      exact slice_sizeTwo_le hG _) _)

omit hG in
/-- The gradient size is homogeneous for complex scalars. -/
theorem slice_sizeZ_smul (c : ℂ) (u : HomOne) : sizeZ g (c • u) = ‖c‖ₑ * sizeZ g u := by
  have hc (B : Form Space) (U W : Space →L[ℝ] ℂ) (h : ∀ i, W (axis i) = c * U (axis i)) :
      length B W = ‖c‖ * length B U := by
    have hp : pair B W W = ‖c‖ ^ 2 * pair B U U := by
      simp only [pair,Finset.mul_sum,h]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.inner,Complex.inner,map_mul,
        show c * U (axis j) * ((starRingEnd ℂ) c * (starRingEnd ℂ) (U (axis i))) =
          (c * (starRingEnd ℂ) c) * (U (axis j) * (starRingEnd ℂ) (U (axis i))) by ring,
        Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
      ring
    rw [length,length,hp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have hs : ((c • u).gradient : Space → _) =ᵐ[volume] fun x => c • u.gradient x := by
    rw [← gradientL_apply,map_smul]
    exact Lp.coeFn_smul _ _
  have he := eLpNorm_const_smul ‖c‖ (fun x => length (g x) (differential u x)) 2 (leafVolume g)
  rw [enorm_norm] at he
  rw [sizeZ,sizeZ,← he]
  refine eLpNorm_congr_ae ?_
  filter_upwards [leafVolume_ac.ae_le hs] with x hx
  refine hc (g x) _ _ fun i => ?_
  rw [differential,differential,hx,cov_axis,cov_axis]
  rfl

end Seminorms
end Curvature.ProductSlab
