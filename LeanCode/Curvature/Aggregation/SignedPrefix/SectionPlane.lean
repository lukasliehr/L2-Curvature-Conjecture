import Curvature.Optical.Bootstrap.Frame.Scalar
import Curvature.Optical.Bootstrap.Prefix.Cap
import Curvature.TransportCap.Rays

/-!
# Sections in slice labels

For Definition `st:fm136-4:face-input`. A section `{v = s}` of a slice is, in the labels `y` of a
slice chart, the plane with the metric `γ_t = (∂_y x)^* g_t` and the area `√det γ_t dy`. A covariant
tensor on the slab restricts to its classical values on the tangent vectors `∂_y x`. The norm of
`H^{1/2}` is the real interpolation norm between the area `L²` space and the domain of the closed
connection gradient of `γ_t`, as in `st:planar:norms` (N2). It does not depend on the constant with
which the metric is compared.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Aggregation

open Angular (Space)
open Heat.Plane (Comparable)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open TransportCap (Plane)

variable {J : Time.Domain} {D : NormalSlab J Space Space} {v : ℝ × Space → ℝ} {K : ℝ}
    (a : TransportCap.SliceChart D v K) (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ J.carrier) (s : ℝ)

/-- The section `{v = s}` at the time `t` in the labels `y`, the plane with the metric `γ_t`. -/
def sectionPlane : Comparable K where
  one_le := hK
  g y := (D.slice (t,a.x t (s,y))).bilinearComp (a.tangent t (s,y)) (a.tangent t (s,y))
  smooth := by
    have hs : ContDiff ℝ ∞ fun y : Plane => (s,y) := contDiff_const.prodMk contDiff_id
    have h1 : ContDiff ℝ ∞ fun y : Plane => D.slice (t,a.x t (s,y)) :=
      ((TransportCap.slice_regular D).spatial ht).comp ((a.smooth_x t ht).comp hs)
    have h2 : ContDiff ℝ ∞ fun y : Plane => a.tangent t (s,y) :=
      (((a.smooth_x t ht).fderiv_right (m := ∞) (by simp)).comp hs).clm_comp contDiff_const
    exact contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun w =>
      (h1.clm_apply (h2.clm_apply contDiff_const)).clm_apply (h2.clm_apply contDiff_const)
  symm y _ _ := Optical.PhaseSlab.slice_symm D (p := (t,a.x t (s,y))) ht _ _
  bounds y u := a.tangent_bounds ht (s,y) u

/-- The classical values of a covariant tensor on the tangent vectors `∂_y x` of a section. -/
def sectionTensor (t s : ℝ) {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    Bootstrap.Field r := fun y =>
  (Tensor.covariantEquiv Sharp.X r).symm ((F (t,a.x t (s,y))).compContinuousLinearMap fun _ =>
    (ContinuousLinearMap.inr ℝ ℝ Space).comp (a.tangent t (s,y))).toMultilinearMap

theorem sectionTensor_apply (t s : ℝ) {r : ℕ}
    (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (y : Plane) (w : Fin r → Plane) :
    Tensor.covariantEquiv Sharp.X r (sectionTensor a t s F y) w =
      F (t,a.x t (s,y)) fun i => ((0:ℝ),a.tangent t (s,y) (w i)) := by
  rw [sectionTensor,LinearEquiv.apply_symm_apply]
  rfl

/-- The extended norm of `H^{1/2}(P)` on the section `P = {v = s}` at the time `t`, for the
classical values of a tensor field. -/
def sectionHalf {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  Planar.fractional (Bootstrap.Root.leaf (sectionPlane a hK ht s)) (1/2) (sectionTensor a t s F)

/-- The norm depends only on the metric of the section, not on its comparison constant. -/
theorem sectionHalf_eq {K' : ℝ} {P : Comparable K'} (h : P.g = (sectionPlane a hK ht s).g)
    {r : ℕ} (F : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) :
    Planar.fractional (Bootstrap.Root.leaf P) (1/2) (sectionTensor a t s F) =
      sectionHalf a hK ht s F := by
  rw [sectionHalf]
  generalize sectionPlane a hK ht s = Q at h ⊢
  generalize sectionTensor a t s F = G
  rcases P with ⟨h₁,g,h₂,h₃,h₄⟩
  rcases Q with ⟨k₁,g',k₂,k₃,k₄⟩
  change g = g' at h
  subst h
  exact Bootstrap.same_graph (Bootstrap.Root.leaf ⟨h₁,g,h₂,h₃,h₄⟩)
    (Bootstrap.Root.leaf ⟨k₁,g,k₂,k₃,k₄⟩) rfl rfl G (1/2)

/-- The area of the section is the metric measure `√det γ_t dy` of the plane. -/
theorem section_area (h : TransportCap.Regular D v) :
    TransportCap.area D v t s = (sectionPlane a hK ht s).μ.map fun y => a.x t (s,y) := by
  have hρ (y : Plane) : a.areaDensity t (s,y) = (sectionPlane a hK ht s).ρ y := by
    refine congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => √A.det) (Matrix.ext fun i k => ?_)
    have hb (i : Fin 2) : EuclideanSpace.basisFun (Fin 2) ℝ i = Sobolev.axis i :=
      EuclideanSpace.basisFun_apply ..
    exact congrArg₂ (fun u w => D.slice (t,a.x t (s,y)) (a.tangent t (s,y) u)
      (a.tangent t (s,y) w)) (hb i) (hb k)
  rw [a.area_eq h ht s]
  simp only [hρ]
  rfl

end Curvature.Aggregation
