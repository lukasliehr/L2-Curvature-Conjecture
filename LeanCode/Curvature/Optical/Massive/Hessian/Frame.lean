import Curvature.Optical.Massive.Rows.Formula
import Curvature.Optical.Estimates.Abelian

/-!
# Torsion and curvature in a moving planar frame

For `st:a16-massive:hessian` retain the bracket of the two frame
fields. Both its contribution on the input derivatives and its
contribution to the scalar rotation curl will be used.
-/

open Filter MeasureTheory Module Set Manifold IsManifold VectorField
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Atlas

variable (P : Plane)

local notation "I" => 𝓘(ℝ,X)
local notation "ξ" => OpenPartialHomeomorph.refl X

def frame : Surface.Frame (E := X) (M := X) (fun x => P.g x) univ where
  dimension := finrank_euclideanSpace_fin
  metric := P.metric
  isOpen := isOpen_univ
  e := P.field
  smooth i := (P.field_smooth i).contMDiffOn
  ortho x _ := P.ortho x

theorem gamma (V : TangentField X X) (x : X) :
    (frame P).Γ V x = P.rotation x (V x) :=
  (P.omega_cov x V 1 0).symm

theorem gamma_axis (i : Fin 2) :
    (frame P).Γ (P.field i) = fun x => spin P x i :=
  funext fun x => gamma P (P.field i) x

theorem gauss (x : X) : (frame P).K x = P.gauss x := by
  have hc : ξ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas 0
  have he : coefficients ξ (fun y => P.g y) = P.g :=
    Temporal.Interior.coefficients_refl _
  have hi (v : TangentSpace I x) : differential hc (show x ∈ (ξ).source from mem_univ _) v = v := by
    change mfderiv I I (id : X → X) x v = _
    rw [mfderiv_id]
    rfl
  have h := P.metric.four_inChart hc (p := x) (mem_univ _)
    (P.e x 0) (P.e x 1) (P.e x 0) (P.e x 1)
  rw [he,hi,hi] at h
  exact h

theorem bracket (x : X) :
    mlieBracket I (P.field 0) (P.field 1) x =
      (-spin P x 0) • P.field 0 x - spin P x 1 • P.field 1 x := by
  have h := P.metric.cov_torsion
    ((P.field_smooth 0).mdifferentiable (by simp) x)
    ((P.field_smooth 1).mdifferentiable (by simp) x)
  rw [← h]
  exact congrArg₂ (· - ·)
    (((frame P).cov_second (mem_univ x) (P.field 0)).trans
      (by rw [gamma_axis]; rfl))
    (((frame P).cov_first (mem_univ x) (P.field 1)).trans
      (by rw [gamma_axis]; rfl))

theorem bracket_coordinates (x : X) :
    fderiv ℝ (fun y => P.e y 1) x (P.e x 0) -
      fderiv ℝ (fun y => P.e y 0) x (P.e x 1) =
        (-spin P x 0) • P.e x 0 - spin P x 1 • P.e x 1 := by
  have h := bracket P x
  rw [← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ,lieBracket] at h
  exact h

theorem gamma_bracket (x : X) :
    (frame P).Γ (mlieBracket I (P.field 0) (P.field 1)) x =
      -(spin P x 0)^2 - (spin P x 1)^2 := by
  rw [gamma, bracket, ← P.rotation_apply]
  change P.rotationForm x ((-spin P x 0) • P.e x 0 - spin P x 1 • P.e x 1) = _
  rw [map_sub, map_smul, map_smul,
    P.rotation_apply, P.rotation_apply]
  change (-spin P x 0) * spin P x 0 - spin P x 1 * spin P x 1 = _
  ring

theorem curl (x : X) :
    fderiv ℝ (fun y => spin P y 1) x (P.e x 0) -
      fderiv ℝ (fun y => spin P y 0) x (P.e x 1) +
        ((spin P x 0)^2 + (spin P x 1)^2) = -P.gauss x := by
  have h := (frame P).curvature isOpen_univ (subset_univ _) (mem_univ x)
    (P.field_smooth 0).contMDiffOn (P.field_smooth 1).contMDiffOn
  rw [gauss,show (frame P).area x (P.field 0 x) (P.field 1 x) = 1 from
    (frame P).area_frame (mem_univ x),mul_one,Surface.Frame.dΓ,
    gamma_bracket,gamma_axis,gamma_axis] at h
  simp only [act,mvfderiv,mfderiv_eq_fderiv,Plane.field] at h
  rw [show -(spin P x 0)^2 - (spin P x 1)^2 = -((spin P x 0)^2 + (spin P x 1)^2) by ring,
    sub_neg_eq_add] at h
  exact h

theorem gauss_smooth : ContDiff ℝ ∞ P.gauss := by
  have h (i j : Fin 2) : ContDiff ℝ ∞
      (fun x => fderiv ℝ (fun y => spin P y i) x (P.e x j)) :=
    ((spin_smooth P i).fderiv_right (by simp)).clm_apply (P.regular j)
  have he : P.gauss = fun x =>
      -(fderiv ℝ (fun y => spin P y 1) x (P.e x 0) -
        fderiv ℝ (fun y => spin P y 0) x (P.e x 1) +
          ((spin P x 0)^2 + (spin P x 1)^2)) :=
    funext fun x => by rw [curl,neg_neg]
  rw [he]
  exact (((h 1 0).sub (h 0 1)).add (((spin_smooth P 0).pow 2).add
    ((spin_smooth P 1).pow 2))).neg

end Curvature.Optical.Massive.Hessian
