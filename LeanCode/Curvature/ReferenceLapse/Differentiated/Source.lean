import Curvature.Elliptic.ReferenceLapse.Quotient
import Curvature.Geometry.TensorEvaluation
import Curvature.ReferenceLapse.Differentiated.Energy
import Curvature.ReferenceLapse.NormalEquation

/-!
# The current and the source of the differentiated lapse equation

For `st:reference-lapse:differentiated:estimates`. On a leaf of a normal product the field
`A = 2nk^♯dn` is continuously differentiable, `|A| ≤ 2|k||dn|` and `|s| ≤ 2|k|(|∇²n|+|Ric|)` where
`0 ≤ n ≤ 1`. The source is continuous by the equation itself.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.ReferenceLapse (tensorNorm_add tensorNorm_smul)
open Green.LogLapse (K P R continuous_K)
open Harmonic (X laplacian volumeMeasure)
open NormalEquation (second current source lapseRate smooth_lapse smooth_rate smooth_second
  rate_equation extension_at potential acceleration)
open Optical.AngularGeometry (NormalSlab)
open Tensor (ofFormField)

local notation "I" => 𝓘(ℝ,X)

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] {D : NormalSlab J X M} {t : ℝ} (ht : t ∈ J.carrier) (x : M)

omit x in
include ht in
/-- The current is continuously differentiable on a leaf. -/
theorem current_regular : ContMDiff I (I).tangent 1 (T% (current D t)) := by
  intro x
  have hx := mem_chart_source X x
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht hχ hx
  have B := e.block
  have hf : ContDiffOn ℝ ∞ (NormalFoliation.flux n h (NormalFoliation.k n g)) W :=
    (contDiffOn_const.mul B.lapse).smul (B.shape_smooth.clm_apply (B.grad_smooth B.lapse))
  have h₁ : ContDiffAt ℝ 1 (NormalFoliation.slice (NormalFoliation.flux n h
      (NormalFoliation.k n g)) t) (chartAt X x x) :=
    ((hf.contDiffAt (B.isOpen.mem_nhds hz)).comp (chartAt X x x)
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  exact (Atlas.vectorCoords_regularAt_iff hχ hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mp
    (h₁.congr_of_eventuallyEq (e.current_slice ht hx hz).symm)

/-- The length of the current. -/
theorem current_length (h : D.n (t,x) ∈ Icc (0:ℝ) 1) :
    √(D.h t x (current D t x) (current D t x)) ≤
      2 * (K (D.riemannian t ht) (ofFormField (second D t)) x *
        (D.riemannian t ht).differentialNorm (NormalEquation.lapse D t) x) := by
  have hG := D.riemannian t ht
  set v := gradient I (D.h t) (NormalEquation.lapse D t) x
  set a := NormalEquation.sharp (D.h t) (second D t) x v with ha
  have h₁ (u : TangentSpace I x) : D.h t x a u = second D t x v u :=
    DFunLike.congr_fun ((hG.toSmoothMetric.invertible x).self_apply_inverse (second D t x v)) u
  have h₂ : √(D.h t x v v) = hG.differentialNorm (NormalEquation.lapse D t) x := by
    rw [show D.h t x v v = hG.differentialNorm (NormalEquation.lapse D t) x ^ 2 from
      Green.LogLapse.f_eq hG _ x,Real.sqrt_sq (hG.differentialNorm_nonneg _ x)]
  have a₀ : 0 ≤ D.h t x a a := by
    rcases eq_or_ne a 0 with h₀ | h₀
    · rw [h₀,map_zero]
    · exact (hG.positive x a h₀).le
  have h₃ : √(D.h t x a a) ≤ K hG (ofFormField (second D t)) x *
      hG.differentialNorm (NormalEquation.lapse D t) x := by
    have h₄ := (le_abs_self _).trans (hG.form_le (second D t) x v a)
    rw [← h₁,h₂] at h₄
    rcases (Real.sqrt_nonneg (D.h t x a a)).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact mul_nonneg (Real.sqrt_nonneg _) (hG.differentialNorm_nonneg _ x)
    · refine le_of_mul_le_mul_right ?_ h₀
      rwa [Real.mul_self_sqrt a₀]
  have hc : current D t x = (2 * D.n (t,x)) • a := rfl
  have h₅ : D.h t x (current D t x) (current D t x) = (2 * D.n (t,x)) ^ 2 * D.h t x a a := by
    rw [hc,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hn : 0 ≤ 2 * D.n (t,x) := mul_nonneg zero_le_two h.1
  rw [h₅,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]
  exact mul_le_mul (by linarith [h.2]) h₃ (Real.sqrt_nonneg _) zero_le_two

/-- The length of the source. -/
theorem source_length (h : D.n (t,x) ∈ Icc (0:ℝ) 1) : |source D ht x| ≤
    2 * (K (D.riemannian t ht) (ofFormField (second D t)) x *
      (P (D.riemannian t ht) (NormalEquation.lapse D t) x + R (D.riemannian t ht) x)) := by
  have hG := D.riemannian t ht
  have h₁ : hG.tensorNorm (acceleration D ht x) ≤
      P hG (NormalEquation.lapse D t) x + R hG x := by
    refine (tensorNorm_add hG _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [← neg_one_smul ℝ,tensorNorm_smul,abs_neg,abs_one,one_mul]
      rfl
    · rw [tensorNorm_smul,abs_of_nonneg (show 0 ≤ NormalEquation.lapse D t x from h.1)]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h.2
  rw [source,abs_mul,abs_mul,abs_neg,abs_two,abs_of_nonneg h.1]
  refine mul_le_mul (mul_le_of_le_one_right zero_le_two h.2)
    ((hG.abs_tensorPair_le _ _).trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)))
    (abs_nonneg _) zero_le_two

omit x in
/-- The source is continuous on a leaf of a maximal vacuum slab. -/
theorem source_continuous (hv : D.Vacuum) (hm : D.Maximal) :
    Continuous fun x => source D ht x := by
  have hG := D.riemannian t ht
  have h₁ : Continuous (laplacian hG (lapseRate D t)) :=
    hG.toSmoothMetric.divergence_continuous (gradient_field hG (smooth_rate ht))
  have h₂ : Continuous (hG.divergence (current D t)) :=
    hG.toSmoothMetric.divergence_continuous (current_regular ht)
  have h₃ : Continuous fun x => potential D ht x := (continuous_K hG (smooth_second ht)).pow 2
  have h₄ : Continuous (lapseRate D t) := (smooth_rate ht).continuous
  refine ((h₁.neg.add (h₃.mul h₄)).sub h₂).congr fun x => ?_
  change -laplacian hG (lapseRate D t) x + potential D ht x * lapseRate D t x -
    hG.divergence (current D t) x = _
  linarith only [rate_equation ht x hv hm]

end Curvature.ReferenceLapse
