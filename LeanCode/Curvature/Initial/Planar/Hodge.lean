import Curvature.Initial.Planar.Decay
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The divergence and curl identity in two coordinates

Lemma 52.1 (`st:PI-ineq:hodge`). Apply the integral identity for
a directional derivative to the constant function and to the
two scalar products in the mixed terms. Integrability of each
product follows from the same fourth-order weight.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.Planar
open Sobolev (axis)
open Parabolic.Graph (Plane)

theorem derivative_zero {A : Plane → ℝ} (ha : ContDiff ℝ 1 A)
    (h : Fast A) (i : Fin 2) (hi : Fast (D i A)) :
    (∫ y, D i A y) = 0 := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1:ℝ)) (g := A) (v := axis i)
    (by simp) (by simpa [D] using! hi.integrable) (by simpa using h.integrable)
    (fun _ _ => differentiableAt_const _) (fun x _ => ha.differentiable (by simp) x)
  simpa [D] using! he

variable {f g : Plane → ℝ}

theorem partial_smooth (h : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (D i f) :=
  (h.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const

theorem interchange (h : ContDiff ℝ ∞ f) (i j : Fin 2) : D i (D j f) = D j (D i f) := by
  funext x
  have hd := (h.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp) x
  have H (i j : Fin 2) : D i (D j f) x = fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) := by
    have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) x)
    simpa [D] using! DFunLike.congr_fun hh.fderiv (axis i)
  rw [H,H]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _

structure Field (f : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : Fast f
  first : ∀ i, Fast (D i f)
  second : ∀ i j, Fast (D i (D j f))

namespace Field

theorem by_parts (hf : Field f) (hg : Field g) (i j : Fin 2) :
    (∫ y, D i f y * D j g y) = - ∫ y, f y * D i (D j g) y := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := D j g) (v := axis i)
    ((hf.first i).mul (hg.first j)).integrable
    (hf.value.mul (hg.second i j)).integrable (hf.value.mul (hg.first j)).integrable
    (fun x _ => hf.smooth.differentiable (by simp) x)
    (fun x _ => (partial_smooth hg.smooth j).differentiable (by simp) x)
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem mixed (hf : Field f) (hg : Field g) :
    (∫ y, D 0 f y * D 1 g y) = ∫ y, D 1 f y * D 0 g y := by
  rw [hf.by_parts hg,hf.by_parts hg,interchange hg.smooth 0 1]

end Field

def gradientSq (f g : Plane → ℝ) (y : Plane) :=
  (D 0 f y)^2 + (D 1 f y)^2 + (D 0 g y)^2 + (D 1 g y)^2

theorem hodge (hf : Field f) (hg : Field g) :
    (∫ y, gradientSq f g y) =
      ∫ y, ((D 0 f y + D 1 g y)^2 + (D 0 g y - D 1 f y)^2) := by
  have h₁ : Integrable (gradientSq f g) := (((hf.first 0).sq.integrable.add
    (hf.first 1).sq.integrable).add (hg.first 0).sq.integrable).add (hg.first 1).sq.integrable
  have h₂ := ((hf.first 0).mul (hg.first 1)).integrable
  have h₃ := ((hf.first 1).mul (hg.first 0)).integrable
  have he : (fun y => (D 0 f y + D 1 g y)^2 + (D 0 g y - D 1 f y)^2) =
      fun y => gradientSq f g y + 2 * (D 0 f y * D 1 g y - D 1 f y * D 0 g y) := by
    funext y
    unfold gradientSq
    ring
  have hh : Integrable (fun y => 2 * (D 0 f y * D 1 g y - D 1 f y * D 0 g y)) :=
    (h₂.sub h₃).const_mul 2
  rw [he,integral_add h₁ hh,integral_const_mul,
    integral_sub h₂ h₃,hf.mixed hg,sub_self,mul_zero,add_zero]

end Curvature.Initial.Planar
