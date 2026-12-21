import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Variation of the frozen Hessian and normal action

Lemma 49.12 (`st:initial-angular:C-lemma`). Both variations use the same
bilinear form, linear functional and ambient Laplacian.
-/

open Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℝ → E} {t : ℝ}

theorem quadratic (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (hn : DifferentiableAt ℝ n t) :
    HasDerivAt (fun s => B (n s) (n s)) (2 * B (n t) (deriv n t)) t := by
  have he := (B.hasFDerivAt.comp_hasDerivAt t hn.hasDerivAt).clm_apply hn.hasDerivAt
  rw [Function.comp_apply,hs (deriv n t),← two_mul] at he
  exact he

theorem unit_tangent (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (hn : DifferentiableAt ℝ n t) (he : ∀ᶠ s in 𝓝 t, B (n s) (n s) = 1) :
    B (n t) (deriv n t) = 0 := by
  have hd := (quadratic B hs hn).congr_of_eventuallyEq
    (show (fun _ => (1:ℝ)) =ᶠ[𝓝 t] (fun s => B (n s) (n s)) from EventuallyEq.symm he)
  have hz := hd.unique (hasDerivAt_const t 1)
  linarith

variable (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (a : E →L[ℝ] ℝ) (c : ℝ) {H F : ℝ → ℝ}
    (he : F =ᶠ[𝓝 t] fun s => c - B (n s) (n s) - H s * a (n s))

include hs he in
theorem first (hn : DifferentiableAt ℝ n t) (hh : DifferentiableAt ℝ H t) :
    deriv F t = -2 * B (n t) (deriv n t) - deriv H t * a (n t) - H t * a (deriv n t) := by
  have hd := ((hasDerivAt_const t c).sub (quadratic B hs hn)).sub
    (hh.hasDerivAt.mul (a.hasFDerivAt.comp_hasDerivAt t hn.hasDerivAt))
  rw [(hd.congr_of_eventuallyEq he).deriv,Function.comp_apply]
  ring

theorem deriv_diff (hn : ContDiffAt ℝ ∞ n t) : DifferentiableAt ℝ (deriv n) t :=
  (((hn.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp))

include hs he in
theorem second (hn : ContDiffAt ℝ ∞ n t) (hh : ContDiffAt ℝ ∞ H t) :
    deriv (deriv F) t =
      -2 * B (deriv n t) (deriv n t) - 2 * B (n t) (deriv (deriv n) t) -
      deriv (deriv H) t * a (n t) - 2 * deriv H t * a (deriv n t) -
      H t * a (deriv (deriv n) t) := by
  have hf : deriv F =ᶠ[𝓝 t] fun s => -2 * B (n s) (deriv n s) -
      deriv H s * a (n s) - H s * a (deriv n s) := by
    filter_upwards [eventually_eventually_nhds.mpr he,
      (hn.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp),
      (hh.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp)] with s h₁ h₂ h₃
    exact first B hs a c h₁ (h₂.differentiableAt one_ne_zero) (h₃.differentiableAt one_ne_zero)
  have dn := (hn.differentiableAt (by simp)).hasDerivAt
  have ddn := (deriv_diff hn).hasDerivAt
  have db := ((B.hasFDerivAt.comp_hasDerivAt t dn).clm_apply ddn).const_mul (-2)
  have dm := (deriv_diff hh).hasDerivAt.mul (a.hasFDerivAt.comp_hasDerivAt t dn)
  have dk := (hh.differentiableAt (by simp)).hasDerivAt.mul (a.hasFDerivAt.comp_hasDerivAt t ddn)
  rw [(((db.sub dm).sub dk).congr_of_eventuallyEq hf).deriv]
  simp only [Function.comp_apply]
  ring

end Curvature.Initial.LocalLevels.Variation
