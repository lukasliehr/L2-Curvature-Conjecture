import Curvature.Graph.Rectangle.Branch

/-!
# Derivatives of the implicit branch where they exist

For Lemma 28.11 the comparison only needs differentiability of
the branch at the two times involved. The derivative of the ambient
map is compared with its value at the origin exactly once.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology NNReal
noncomputable section

namespace Curvature.Graph.Rectangle
open Hilbert.ImplicitBall (vertical horizontal pair_eq pair_norm)

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ C t : ℝ} {F : Domain E → Y} {J : E ≃L[ℝ] Y}

theorem graph_derivative {v : ℝ → E} (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s => pair s (v s)) (pair (1:ℝ) (deriv v t)) t := by
  simp_rw [pair_eq]
  exact ((horizontal ℝ E).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add
    ((vertical ℝ E).hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt)

namespace Data

variable [CompleteSpace E] (h : Data a ρ C F J)

theorem differentiated (ht : |t| < width a ρ C) (hv : DifferentiableAt ℝ h.branch t) :
    fderiv ℝ F (pair t (h.branch t)) (pair (1:ℝ) (deriv h.branch t)) = 0 := by
  have he : F ∘ (fun s => pair s (h.branch s)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.eventually_mem (abs_lt.mp ht)] with s hs using h.root (abs_lt.mpr hs)
  have hd := (h.diff_at ht (h.spec ht).1).hasFDerivAt.comp_hasDerivAt t (graph_derivative hv)
  exact hd.unique ((hasDerivAt_const t (0:Y)).congr_of_eventuallyEq he)

theorem derivative_formula (ht : |t| < width a ρ C) (hv : DifferentiableAt ℝ h.branch t) :
    deriv h.branch t = -((Dy F t (h.branch t)).inverse (Dx F t (h.branch t) 1)) := by
  have he := h.differentiated ht hv
  rw [pair_eq (1:ℝ),map_add] at he
  have h₀ : Dy F t (h.branch t) (deriv h.branch t) = -Dx F t (h.branch t) 1 :=
    eq_neg_of_add_eq_zero_right he
  have hg := congrArg (Dy F t (h.branch t)).inverse h₀
  rwa [(h.invertible ht).1.inverse_apply_self,map_neg] at hg

theorem derivative_bound (ht : |t| < width a ρ C) (hv : DifferentiableAt ℝ h.branch t) :
    ‖deriv h.branch t‖ ≤ 2*C^2 := by
  have hh := (Dx F t (h.branch t)).le_of_opNorm_le (h.clock_bound ht (h.spec ht).1) 1
  rw [norm_one,mul_one] at hh
  rw [h.derivative_formula ht hv,norm_neg]
  refine ((Dy F t (h.branch t)).inverse.le_of_opNorm_le (h.invertible ht).2 _).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by have := h.positive; positivity)

theorem at_zero (hv : DifferentiableAt ℝ h.branch 0) :
    deriv h.branch 0 = -J.symm (fderiv ℝ F 0 (pair (1:ℝ) 0)) := by
  have he := h.differentiated h.zero_mem hv
  rw [h.vanish,pair_eq (1:ℝ),map_add] at he
  have h₀ : Dy F 0 0 (deriv h.branch 0) = -fderiv ℝ F 0 (pair (1:ℝ) 0) :=
    eq_neg_of_add_eq_zero_right he
  rw [h.initial] at h₀
  exact J.injective (by rw [map_neg,J.apply_symm_apply]; exact h₀)

theorem derivative_change (ht : |t| < width a ρ C) (hv : DifferentiableAt ℝ h.branch t)
    (hv₀ : DifferentiableAt ℝ h.branch 0) :
    ‖deriv h.branch t - deriv h.branch 0‖ ≤ C^2 * (1+2*C^2)^2 * |t| := by
  let z := pair t (h.branch t)
  let d := pair (1:ℝ) (deriv h.branch t)
  have he : J (deriv h.branch t - deriv h.branch 0) =
      (fderiv ℝ F 0 - fderiv ℝ F z) d := by
    have hh := h.differentiated h.zero_mem hv₀
    rw [h.vanish] at hh
    have hx : fderiv ℝ F 0 (pair (1:ℝ) (deriv h.branch 0)) = 0 := hh
    have hy : fderiv ℝ F z d = 0 := h.differentiated ht hv
    have hj (w : E) : J w = fderiv ℝ F 0 (vertical ℝ E w) :=
      (DFunLike.congr_fun h.initial w).symm
    rw [map_sub,hj,hj,sub_apply,hy,sub_zero]
    unfold d
    rw [pair_eq,map_add]
    rw [pair_eq,map_add] at hx
    rw [eq_neg_of_add_eq_zero_left hx]
    abel
  have hc := h.positive
  have hz : ‖z‖ ≤ (1+2*C^2)*|t| := by
    rw [show z = _ from rfl,pair_norm,Real.norm_eq_abs,add_mul,one_mul]
    exact add_le_add le_rfl (h.small ht)
  have hd : ‖d‖ ≤ 1+2*C^2 := by
    rw [show d = _ from rfl,pair_norm,norm_one]
    exact add_le_add le_rfl (h.derivative_bound ht hv)
  have hn : ‖fderiv ℝ F 0 - fderiv ℝ F z‖ ≤ C * ‖z‖ := by
    rw [norm_sub_rev]
    exact h.near z (h.inside ht (h.spec ht).1)
  have ha := J.symm.toContinuousLinearMap.le_of_opNorm_le h.inverse
    (J (deriv h.branch t - deriv h.branch 0))
  change ‖J.symm (J _)‖ ≤ _ at ha
  rw [J.symm_apply_apply,he] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left
    ((fderiv ℝ F 0 - fderiv ℝ F z).le_of_opNorm_le hn d) hc.le).trans ?_)
  calc
    _ ≤ C * (C * ((1+2*C^2)*|t|) * (1+2*C^2)) := by gcongr
    _ = _ := by ring

theorem derivative (ht : |t| < width a ρ C) (hv : DifferentiableAt ℝ h.branch t)
    (hv₀ : DifferentiableAt ℝ h.branch 0) :
    deriv h.branch t = -(Dy F t (h.branch t)).inverse (Dx F t (h.branch t) 1) ∧
    ‖deriv h.branch t‖ ≤ 2*C^2 ∧
    ‖deriv h.branch t - deriv h.branch 0‖ ≤ C^2 * (1+2*C^2)^2 * |t| :=
  ⟨h.derivative_formula ht hv,h.derivative_bound ht hv,h.derivative_change ht hv hv₀⟩

end Data
end Curvature.Graph.Rectangle
