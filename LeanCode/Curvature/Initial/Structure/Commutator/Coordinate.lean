import Curvature.Geometry.RicciFrames
import Curvature.Geometry.OpenConnection

/-!
# Coordinate divergence and Lie brackets

For `st:x3-067:leaf-commutators`, cyclicity of trace cancels the
first-derivative products. The curl of the density correction is the
trace of curvature, which vanishes by skew symmetry. This works in
every smooth coordinate chart, including a level chart.
-/

open Filter Module Set VectorField
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Coordinate
open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {x : E} {G : E → Form E} {X Y : E → E}

def div (G : E → Form E) (X : E → E) (x : E) :=
  traceL (fderiv ℝ X x + christoffel G x (X x))

theorem cyclic (A B : E →L[ℝ] E) : traceL (A.comp B) = traceL (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem curvature_trace (hG : IsMetricOn G U) (hx : x ∈ U) (v w : E) :
    traceL (curvatureOp (christoffel G) x v w) = 0 := by
  letI := FiniteDimensional.complete ℝ E
  let b := finBasis ℝ E
  let A := curvatureOp (christoffel G) x v w
  have he : traceL A = ∑ i, ∑ k, (gram (G x) b)⁻¹ i k * curvatureValue G x v w (b k) (b i) := by
    rw [traceL_eq_sum _ b]
    exact Finset.sum_congr rfl fun i _ => hG.coord_inverse_gram hx b _ i
  have hn : traceL A = - traceL A := by
    rw [he,← Finset.sum_neg_distrib]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG.inverse_gram_symm hx b k i,hG.curvatureValue_swap_last hx v w (b i) (b k),mul_neg]
  change traceL A = 0
  linarith

theorem density_closed (hG : IsMetricOn G U) (hx : x ∈ U) (v w : E) :
    traceL (fderiv ℝ (christoffel G) x v w) = traceL (fderiv ℝ (christoffel G) x w v) := by
  let Γ := christoffel G
  have he : curvatureOp Γ x v w =
      (fderiv ℝ Γ x v w + (Γ x v).comp (Γ x w)) -
      (fderiv ℝ Γ x w v + (Γ x w).comp (Γ x v)) := rfl
  have H := curvature_trace hG hx v w
  rw [he,map_sub,map_add,map_add,cyclic,sub_eq_zero,add_left_inj] at H
  exact H

theorem derivative (hG : IsMetricOn G U) (hx : x ∈ U) (hX : ContDiffAt ℝ ∞ X x) (v : E) :
    fderiv ℝ (div G X) x v =
      traceL (fderiv ℝ (fderiv ℝ X) x v) + traceL (christoffel G x (fderiv ℝ X x v)) +
      traceL (fderiv ℝ (christoffel G) x v (X x)) := by
  letI := FiniteDimensional.complete ℝ E
  have h₁ := (hX.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₂ := (hG.smooth_christoffel.contDiffAt (hG.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h₃ := h₁.hasFDerivAt.add (h₂.hasFDerivAt.clm_apply (hX.differentiableAt (by simp)).hasFDerivAt)
  have hd := DFunLike.congr_fun (traceL.hasFDerivAt.comp x h₃).fderiv v
  refine hd.trans ?_
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,map_add]
  ring

theorem bracket (hG : IsMetricOn G U) (hx : x ∈ U) (hX : ContDiffAt ℝ ∞ X x)
    (hY : ContDiffAt ℝ ∞ Y x) :
    div G (lieBracket ℝ X Y) x =
      fderiv ℝ (div G Y) x (X x) - fderiv ℝ (div G X) x (Y x) := by
  have h₁ := hX.differentiableAt (by simp)
  have h₂ := hY.differentiableAt (by simp)
  have h₃ := (hX.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₄ := (hY.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd := ((h₄.hasFDerivAt.clm_apply h₁.hasFDerivAt).sub
    (h₃.hasFDerivAt.clm_apply h₂.hasFDerivAt)).fderiv
  change fderiv ℝ (lieBracket ℝ X Y) x = _ at hd
  have hs {Z : E → E} (hZ : ContDiffAt ℝ ∞ Z x) (v : E) :
      (fderiv ℝ (fderiv ℝ Z) x).flip v = fderiv ℝ (fderiv ℝ Z) x v := by
    ext1 w
    exact (hZ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
      (by simp) w v
  rw [derivative hG hx hX,derivative hG hx hY,div,lieBracket,hd,hs hY,hs hX]
  simp only [map_add,map_sub]
  rw [cyclic,density_closed hG hx (X x) (Y x)]
  ring

end Curvature.Initial.LocalLevels.Coordinate
