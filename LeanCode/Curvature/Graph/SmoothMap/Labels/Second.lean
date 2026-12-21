import Curvature.Graph.SmoothMap.Labels.Representative

/-!
# Reading a weak Hessian in operator norm

For `st:fd030-3:smooth-map`, evaluation on two directions is
bounded by the full Euclidean array norm with coefficient one.
The Hessian need only be linear on the corresponding a.e. classes.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Sobolev (Gradient axis)
open Weighted (LocalSobolev Region hessian vol)
open Mixed (unitIndex)
open Spaces (Patch)

theorem assemble_le (u : Fin 3 → Slope) :
    ‖Graph.assemble u‖ ≤ ‖WithLp.toLp 2 u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← Sobolev.sum_coord_axis x,map_sum]
  conv_rhs => rw [Sobolev.sum_coord_axis]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,Graph.assemble_axis,norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sobolev.gradient_norm_sq,EuclideanSpace.real_norm_sq_eq]
  simpa only [Real.norm_eq_abs,sq_abs,mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun i => ‖x i‖) (fun i => ‖u i‖)

def bilinear : Gradient 3 X →L[ℝ] Hess :=
  LinearMap.toContinuousLinearMap {
    toFun H := Graph.assemble fun i => Graph.assemble (H i).ofLp
    map_add' H G := by
      ext x y
      simp only [Graph.assemble,sum_apply,ContinuousLinearMap.smulRight_apply,PiLp.add_apply,
        smul_apply,add_apply,smul_add,Finset.sum_add_distrib]
    map_smul' c H := by
      ext x y
      simp only [Graph.assemble,sum_apply,ContinuousLinearMap.smulRight_apply,PiLp.smul_apply,
        smul_apply,smul_comm c,Finset.smul_sum,RingHom.id_apply] }

theorem bilinear_le (H : Gradient 3 X) : ‖bilinear H‖ ≤ ‖H‖ := by
  refine (assemble_le (fun i => Graph.assemble (H i).ofLp)).trans ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : Graph.assemble (H i).ofLp = innerSL ℝ (H i) :=
    Weighted.Elliptic.dual_eq fun _ => Graph.assemble_axis ..
  simp only [he,innerSL_apply_norm,le_refl]

theorem second_eq (Ω : Region) (f : X → ℝ) (x : X) :
    Graph.second Ω f x = bilinear (hessian Ω f x) := rfl

variable {Ω : Region} {f g : X → ℝ}

theorem second_add (hf : LocalSobolev Ω 2 f) (hg : LocalSobolev Ω 2 g) :
    Graph.second Ω (f+g) =ᵐ[vol Ω] Graph.second Ω f + Graph.second Ω g := by
  have he (i j) := Weighted.derivative_unique (Sobolev.HasWeakDeriv.add
    (hf.partial (α := unitIndex i + unitIndex j) (by simp))
    (hg.partial (α := unitIndex i + unitIndex j) (by simp)))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
  have h : hessian Ω (f+g) x = hessian Ω f x + hessian Ω g x :=
    PiLp.ext fun i => PiLp.ext (hx i)
  rw [Pi.add_apply,second_eq,second_eq,second_eq,h,map_add]

theorem second_smul (t : ℝ) (hf : LocalSobolev Ω 2 f) :
    Graph.second Ω (t • f) =ᵐ[vol Ω] t • Graph.second Ω f := by
  have he (i j) := Weighted.derivative_unique (Sobolev.HasWeakDeriv.smul
    (hf.partial (α := unitIndex i + unitIndex j) (by simp)) t)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
  have h : hessian Ω (t • f) x = t • hessian Ω f x :=
    PiLp.ext fun i => PiLp.ext (hx i)
  rw [Pi.smul_apply,second_eq,second_eq,h,map_smul]

theorem second_size (P : Patch) (β : ℝ) (f : X → ℝ) :
    P.size β 2 (Graph.second P.D f) ≤ P.size β 2 (hessian P.D f) := by
  apply add_le_add
  · apply eLpNorm_mono
    intro x
    rw [Patch.weighted,Patch.weighted,norm_smul,norm_smul,second_eq]
    exact mul_le_mul_of_nonneg_left (bilinear_le _) (norm_nonneg _)
  · apply eLpNorm_mono
    intro x
    rw [second_eq]
    exact bilinear_le _

theorem second_mem (P : Patch) (β : ℝ) (hf : LocalSobolev P.D 2 f)
    (h : P.size β 2 (Graph.second P.D f) < ⊤) :
    P.Mem β 2 (Graph.second P.D f) := by
  have hm : AEStronglyMeasurable (Graph.second P.D f) P.μ := by
    have he : Graph.second P.D f = bilinear ∘ hessian P.D f := funext (second_eq P.D f)
    rw [he]
    exact bilinear.continuous.comp_aestronglyMeasurable hf.hessian_local.aestronglyMeasurable
  have hw : AEStronglyMeasurable (fun x => P.w x ^ β) P.μ := (P.smooth.continuousOn.rpow_const (fun x hx =>
    Or.inl (P.positive x hx).ne')).aestronglyMeasurable P.D.isOpen.measurableSet
  exact ⟨⟨hw.smul hm,(ENNReal.add_lt_top.mp h).1⟩,hm,(ENNReal.add_lt_top.mp h).2⟩

end Curvature.Graph.SmoothMap
