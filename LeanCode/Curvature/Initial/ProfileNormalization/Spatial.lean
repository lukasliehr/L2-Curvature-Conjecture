import Curvature.Initial.ProfileNormalization.Basic
import Curvature.Initial.SmoothProfile.Metric
import Curvature.Initial.FirstOrder.Metric.Array

/-!
# Spatial derivatives of normalized profiles

Lemma `st:scalar-assembly:selected-packet:words`. Subtraction of the
angular background disappears under one spatial derivative. The
connection term of the Hessian is linear in this same derivative.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

open DiagonalCaps (Geometry)

def scaled (t c : ℝ) (f : Space → ℝ) (x : Space) := t⁻¹ * (f x - c)
def promote (f : Space → ℝ) (x : Space) := (f x : ℂ)

theorem scaled_deriv (t c : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    fderiv ℝ (scaled t c f) x = t⁻¹ • fderiv ℝ f x := by
  have hd := hf.differentiable (by simp) x
  unfold scaled
  rw [fderiv_const_mul (hd.sub_const c),fderiv_sub_const]

theorem scaled_gradient (G : Geometry) {t : ℝ} (ht : 0 < t) (c : ℝ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖gradientSize G.metric (promote (scaled t c f)) x‖ ≤
      2 * t⁻¹ * ‖classicalGradient f x‖ := by
  have he (r : Space → ℝ) : gradientSize G.metric (promote r) x = G.gradLength r x := by
    simp [gradientSize,Double.Metric.complexGradient,Double.Metric.complexLength,
      Double.Metric.grad,Chart.scalarGradient,promote,Geometry.gradLength,Double.Metric.length,
      Continuity.length]
    rfl
  rw [he,Real.norm_of_nonneg (show 0 ≤ G.gradLength (scaled t c f) x from Metric.nonneg ..)]
  refine (Metric.gradient G x _).trans ?_
  rw [scaled_deriv t c hf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (FirstOrder.Metric.op_le_gradient f x) (by positivity)) (by norm_num)

theorem scaled_hessian (G : Geometry) (t c : ℝ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x u v : Space) :
    G.metric.complexHessian (promote (scaled t c f)) x u v =
      (↑(t⁻¹ * G.metric.hess f x u v) : ℂ) := by
  have hh : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  apply Complex.ext
  · simp only [Double.Metric.complexHessian,Double.Metric.hess,Chart.scalarHessian,
      Chart.oneFormD_apply,promote,Complex.ofReal_re]
    rw [funext (scaled_deriv t c hf),fderiv_fun_const_smul hh]
    simp only [smul_apply,smul_eq_mul,mul_sub]
  · simp [Double.Metric.complexHessian,Double.Metric.hess,Chart.scalarHessian,
      Chart.oneFormD_apply,promote]

theorem scaled_second (G : Geometry) (w : Sphere) {t : ℝ} (ht : 0 < t) (c : ℝ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖(G.phase w).complexSize (promote (scaled t c f)) x‖ ≤
      t⁻¹ * ‖(G.phase w).realSize f x‖ := by
  obtain ⟨z,hz,he,_⟩ := (G.phase w).complex_attained (mem_univ x) (promote (scaled t c f))
  obtain ⟨_,_,_,hb⟩ := (G.phase w).real_attained (mem_univ x) f
  rw [← he,Real.norm_of_nonneg (norm_nonneg _),scaled_hessian G t c hf,
    Complex.norm_real,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact mul_le_mul_of_nonneg_left ((hb z hz).trans (le_abs_self _)) (by positivity)

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem remainder_eq (w : Sphere) :
    h.symbol.r w = promote (scaled (W.V ε) (W.background w) (spatial D W w)) := by
  funext x
  exact (changeScale_apply _ _).trans (by rw [div_eq_inv_mul]; rfl)

theorem grad (w : Sphere) (x : Space) :
    ‖gradientSize D.geometry.metric (h.symbol.r w) x‖ ≤
      2 * (W.V ε)⁻¹ * ‖classicalGradient (spatial D W w) x‖ := by
  rw [h.remainder_eq]
  exact scaled_gradient _ (posV D W) _ (h.spatial_regular w) _

theorem hess (w : Sphere) (x : Space) :
    ‖(D.geometry.phase w).complexSize (h.symbol.r w) x‖ ≤
      (W.V ε)⁻¹ * ‖(D.geometry.phase w).realSize (spatial D W w) x‖ := by
  rw [h.remainder_eq]
  exact scaled_second _ _ (posV D W) _ (h.spatial_regular w) _

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
