import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A second derivative with a prescribed connection correction

Lemma 49.4 (`st:fm062-1:angular-chain`). Differentiate the
operator-valued first derivative. The new direction `v` is the
first slot and the argument `e` of the old differential is second.
-/

open Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.AngularChain

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : X} {A : E → F} {Z : X → E}

theorem corrected (hA : ContDiffAt ℝ 2 A (Z x)) (hZ : ContDiffAt ℝ 2 Z x)
    (v e c : X) :
    fderiv ℝ (fderiv ℝ (A ∘ Z)) x v e - fderiv ℝ (A ∘ Z) x c =
      fderiv ℝ (fderiv ℝ A) (Z x) (fderiv ℝ Z x v) (fderiv ℝ Z x e) +
        fderiv ℝ A (Z x) (fderiv ℝ (fderiv ℝ Z) x v e - fderiv ℝ Z x c) := by
  have hd := hZ.differentiableAt (by norm_num)
  have he : fderiv ℝ (A ∘ Z) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ A (Z y)).comp (fderiv ℝ Z y) := by
    filter_upwards [hZ.eventually (by simp),hd.continuousAt.eventually (hA.eventually (by simp))]
      with y h₁ h₂
    exact fderiv_comp y (h₂.differentiableAt (by norm_num)) (h₁.differentiableAt (by norm_num))
  have da := ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have dz := ((hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hh := ((da.hasFDerivAt.comp x hd.hasFDerivAt).clm_comp dz.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hh
  rw [he.fderiv_eq,hh,he.self_of_nhds,map_sub,← add_sub_assoc,add_comm]
  rfl

end Curvature.Initial.AngularChain
