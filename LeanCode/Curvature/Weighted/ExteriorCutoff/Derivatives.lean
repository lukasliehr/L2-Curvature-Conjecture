import Curvature.Weighted.FilledMetric
import Curvature.Elliptic.Space.Approximation

/-!
# Derivatives of the exterior cutoff

For `st:fd204-1:exterior-cutoff` the dilations act on the two
ordered tuples of derivatives. The two constant regions give open
neighbourhoods off the closed annulus.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

theorem scaled_gradient (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    classicalGradient (fun y => f (s • y)) = fun y => s • classicalGradient f (s • y) := by
  let L : X →L[ℝ] X := s • ContinuousLinearMap.id ℝ X
  funext y
  ext i
  change fderiv ℝ (f ∘ L) y (axis i) = s • fderiv ℝ f (L y) (axis i)
  rw [fderiv_comp _ (hf.differentiable (by simp) _) L.differentiableAt,L.fderiv,
    ContinuousLinearMap.comp_apply,show L (axis i) = s • axis i from rfl,map_smul]

theorem scaled_hessian (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    classicalHessian (fun y => f (s • y)) = fun y => s^2 • classicalHessian f (s • y) := by
  let g := fun y => classicalGradient f (s • y)
  have hg : ContDiff ℝ ∞ g := (classicalGradient_smooth hf).comp (by fun_prop)
  have he : classicalGradient (fun y => s • g y) = fun y => s • classicalGradient g y := by
    funext y
    apply PiLp.ext
    intro i
    change fderiv ℝ (s • g) y (axis i) = s • fderiv ℝ g y (axis i)
    rw [fderiv_const_smul (hg.differentiable (by simp) _)]
    rfl
  unfold classicalHessian
  rw [scaled_gradient hf,he]
  have h := scaled_gradient (classicalGradient_smooth hf) s
  change classicalGradient g = _ at h
  simp only [h,smul_smul,sq]

theorem constant_derivatives {z : E} (he : f =ᶠ[𝓝 x] fun _ => z) :
    classicalGradient f x = 0 ∧ classicalHessian f x = 0 := by
  have hh : classicalGradient f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    apply PiLp.ext
    intro i
    change fderiv ℝ f y (axis i) = 0
    have hh : f =ᶠ[𝓝 y] fun _ => z := hy
    rw [hh.fderiv_eq,fderiv_const_apply]
    rfl
  refine ⟨hh.eq_of_nhds,?_⟩
  apply PiLp.ext
  intro i
  change fderiv ℝ (classicalGradient f) x (axis i) = 0
  rw [hh.fderiv_eq,fderiv_const_apply]
  rfl

theorem complementary (r : ℝ) :
    classicalGradient (θR r) = -classicalGradient (χR r) ∧
    classicalHessian (θR r) = -classicalHessian (χR r) := by
  have hd := (FilledMetric.χR_smooth r).differentiable (by simp)
  have he : classicalGradient (θR r) = -classicalGradient (χR r) := by
    funext y
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun z => 1 - χR r z) y (axis i) = -fderiv ℝ (χR r) y (axis i)
    rw [((hd y).hasFDerivAt.const_sub (1:ℝ)).fderiv]
    rfl
  refine ⟨he,?_⟩
  unfold classicalHessian
  rw [he]
  funext y
  apply PiLp.ext
  intro i
  change fderiv ℝ (-classicalGradient (χR r)) y (axis i) =
    -fderiv ℝ (classicalGradient (χR r)) y (axis i)
  rw [fderiv_neg]
  rfl

def annulus (r : ℝ) : Set X := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 2*r}

theorem inner (hr : 0 < r) (hx : ‖x‖ ≤ r) : χR r x = 0 :=
  sub_eq_zero.mpr ((truncation_properties hr).2.2.2.1 x hx).symm

theorem outer (hr : 0 < r) (hx : 2*r ≤ ‖x‖) : χR r x = 1 :=
  sub_eq_self.mpr ((truncation_properties hr).2.2.2.2 x hx)

theorem support (hr : 0 < r) (hx : x ∉ annulus r) :
    classicalGradient (χR r) x = 0 ∧ classicalHessian (χR r) x = 0 ∧
    classicalGradient (θR r) x = 0 ∧ classicalHessian (θR r) x = 0 := by
  have h : ∃ c : ℝ, χR r =ᶠ[𝓝 x] fun _ => c := by
    by_cases h : ‖x‖ < r
    · exact ⟨0,(continuous_norm.continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ hy => inner hr (le_of_lt hy)⟩
    have hu : 2*r < ‖x‖ := lt_of_not_ge (fun hu => hx ⟨le_of_not_gt h,hu⟩)
    exact ⟨1,(continuous_norm.continuousAt.eventually (lt_mem_nhds hu)).mono
      fun _ hy => outer hr (le_of_lt hy)⟩
  obtain ⟨_,hc⟩ := h
  obtain ⟨hg,hh⟩ := constant_derivatives hc
  simp [hg,hh,(complementary r).1,(complementary r).2]

end Curvature.Weighted.ExteriorCutoff
