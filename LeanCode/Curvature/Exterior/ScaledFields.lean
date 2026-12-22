import Curvature.Exterior.Pointwise
import Curvature.Exterior.Rescale
import Curvature.Exterior.Acceleration

/-!
# Rescaled normal fields on the closed slab

For `st:fd094-1:rescale` the rescaled second form gains one factor
of the length scale. The observer form has the same pullback factor
as the Lorentzian form. The actual normal acceleration is evaluated
using any positive extension at a face.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior

open Einstein (X Mat Sym SpatialVector point spacePart)
open Einstein.BottomConstraints (domain mem_domain NormalExtension ambient)
open Parabolic.Graph (metricGradient)
open Sobolev (axis classicalGradient)

variable {p : Parameters} {η t R : ℝ} {f : Fields} {z : X} {x : SpatialVector}

namespace Fields

/-- Only the geometric fields are pulled back. This definition makes
no claim about the annular hypotheses for the new coordinates. -/
def scaled (f : Fields) (R : ℝ) (c : SpatialVector) : Fields :=
  ⟨f.S / lengthScale R, f.n ∘ placement R c, f.g ∘ placement R c, f.e⟩

theorem observer_pullback (f : Fields) (hR : 0 < R) (c : SpatialVector) (z u v : X) :
    (f.scaled R c).observer z u v =
      (lengthScale R ^ 2)⁻¹ * f.observer (placement R c z)
        (fderiv ℝ (placement R c) z u) (fderiv ℝ (placement R c) z v) := by
  have hl := (scale_pos hR).ne'
  simp only [observer,spacetime,T,scaled,Rescale.normal_comp,Rescale.ambient_comp,
    Function.comp_apply,Rescale.placement_deriv_apply,map_smul,smul_apply,smul_eq_mul]
  field_simp

theorem scaled_gradient (f : Fields) (R : ℝ) (c : SpatialVector) (t : ℝ) (x : SpatialVector) :
    metricGradient ((f.scaled R c).spatial t) (Real.log ∘ (f.scaled R c).lapse t) x =
      lengthScale R • metricGradient (f.spatial (lengthScale R * t))
        (Real.log ∘ f.lapse (lengthScale R * t)) (c + lengthScale R • x) := by
  have he : Real.log ∘ (f.scaled R c).lapse t =
      fun y => (Real.log ∘ f.lapse (lengthScale R * t)) (c + lengthScale R • y) := by
    funext y
    simp only [Function.comp_apply,lapse,scaled,placement_point]
  have hg : (f.scaled R c).spatial t x = f.spatial (lengthScale R * t) (c + lengthScale R • x) := by
    simp only [spatial,scaled,Function.comp_apply,placement_point]
  rw [metricGradient,metricGradient,hg,← map_smul]
  congr 1
  apply PiLp.ext
  intro i
  rw [he]
  let F := Real.log ∘ f.lapse (lengthScale R * t)
  change fderiv ℝ (fun y => F (c + lengthScale R • y)) x (axis i) =
    lengthScale R • fderiv ℝ F (c + lengthScale R • x) (axis i)
  rw [fderiv_comp_smul (f := fun y => F (c + y)),fderiv_comp_add_left]
  rfl

end Fields

namespace Input

variable (d : Input p η f)
include d

theorem scaled_data (hR : 0 < R) (c : SpatialVector) :
    Einstein.BottomConstraints.Data (f.scaled R c).S univ (f.scaled R c).n (f.scaled R c).g :=
  Rescale.data hR c d.geometry

theorem scaled_second (hR : 0 < R) (c : SpatialVector) (ht : t ∈ Icc 0 (f.scaled R c).S)
    (x : SpatialVector) :
    (f.scaled R c).k t x =
      lengthScale R • f.k (lengthScale R * t) (c + lengthScale R • x) := by
  have h := Rescale.second hR c d.geometry (z := point t x)
    (mem_domain.mpr ⟨ht,mem_univ _⟩)
  rw [placement_point] at h
  exact h

theorem scaled_maximal (hR : 0 < R) (c : SpatialVector) (ht : t ∈ Icc 0 (f.scaled R c).S)
    (x : SpatialVector) :
    Einstein.ConstraintFields.trace ((f.scaled R c).spatial t) ((f.scaled R c).k t) x = 0 := by
  have ht' : lengthScale R * t ∈ Icc 0 f.S := by
    rw [mul_comm]
    exact ⟨mul_nonneg ht.1 (scale_pos hR).le,(le_div_iff₀ (scale_pos hR)).mp ht.2⟩
  have hg : (f.scaled R c).spatial t x = f.spatial (lengthScale R * t) (c + lengthScale R • x) := by
    simp only [Fields.spatial,Fields.scaled,Function.comp_apply,placement_point]
  have he := congrArg (lengthScale R * ·) (d.maximal _ ht' (c + lengthScale R • x))
  rw [mul_zero] at he
  simp only [Einstein.ConstraintFields.trace,Finset.mul_sum] at he
  simp only [Einstein.ConstraintFields.trace,d.scaled_second hR c ht,hg,Matrix.smul_apply,
    smul_eq_mul]
  simp only [mul_left_comm (lengthScale R)] at he
  exact he

theorem scaled_logVector (hR : 0 < R) (c : SpatialVector) (ht : t ∈ Icc 0 (f.scaled R c).S)
    (x : SpatialVector) :
    metricGradient ((f.scaled R c).spatial t) (Real.log ∘ (f.scaled R c).lapse t) x =
      lengthScale R • f.logVector (placement R c (point t x)) := by
  have ht' : lengthScale R * t ∈ Icc 0 f.S := by
    rw [mul_comm]
    exact ⟨mul_nonneg ht.1 (scale_pos hR).le,(le_div_iff₀ (scale_pos hR)).mp ht.2⟩
  rw [Fields.scaled_gradient,placement_point,Fields.logVector,d.logDerivative_eq ht']
  rfl

/-- These are actual extension jets. The resulting formula is
independent of the choice of extension. -/
theorem scaled_acceleration (hR : 0 < R) (c : SpatialVector) (ht : t ∈ Icc 0 (f.scaled R c).S)
    (A : NormalExtension (f.scaled R c).S univ (f.scaled R c).n (f.scaled R c).g)
    (hv : point t x ∈ A.V) :
    let T := Einstein.BottomConstraints.normal A.N
    let y := point t x
    fderiv ℝ T y (T y) + Chart.christoffel (ambient A.N A.G) y (T y) (T y) =
      point 0 (lengthScale R • f.logVector (placement R c y)) := by
  exact (Rescale.acceleration (d.scaled_data hR c) A ht hv).trans
    (congrArg (point 0) (d.scaled_logVector hR c ht x))

end Input
end Curvature.Exterior
