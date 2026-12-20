import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Covariant jets in an open chart

The covariant slot formula in `st:geometry:tensor-derivative`, with the direction of
differentiation first. A linear map acting on every input of a multilinear form has
a differential at the identity. Its value in direction `L` is precisely the sum of
the separate actions of `L`, one per slot. This packages that sum as a continuous
bilinear map, allowing smoothness to be proved without a basis.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}

/-- The sum of the infinitesimal actions in the input slots of a covariant tensor. -/
def slotAction (q : ℕ) :
    (E →L[ℝ] E) →L[ℝ] (E [×q]→L[ℝ] ℝ) →L[ℝ] (E [×q]→L[ℝ] ℝ) :=
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin q => E) (fun _ : Fin q => E) ℝ
  (P.linearDeriv (fun _ => ContinuousLinearMap.id ℝ E)).comp
    (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E →L[ℝ] E)))

theorem slotAction_apply (L : E →L[ℝ] E) (A : E [×q]→L[ℝ] ℝ) (v : Fin q → E) :
    slotAction (E := E) q L A v = ∑ i, A (Function.update v i (L (v i))) := by
  simp only [slotAction, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change A (fun j => Function.update (fun _ : Fin q => ContinuousLinearMap.id ℝ E) i L j (v j))
    = A _
  congr 1
  funext j
  exact Function.apply_update (fun k (f : E →L[ℝ] E) => f (v k))
    (fun _ => ContinuousLinearMap.id ℝ E) i L j

/-- Part 2, equation `sc:geometry:covariant-tensor`, in arbitrary constant coordinate
directions. The field `Γ` is the bilinear Christoffel map in this chart. -/
def covDeriv (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E [×q]→L[ℝ] ℝ)
    (x : E) : E [×q + 1]→L[ℝ] ℝ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) ℝ).symm
    (fderiv ℝ A x - ((slotAction (E := E) q).flip (A x)).comp (Γ x))

theorem covDeriv_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E [×q]→L[ℝ] ℝ)
    (x : E) (v : Fin (q + 1) → E) :
    covDeriv Γ A x v = fderiv ℝ A x (v 0) (Fin.tail v) -
      ∑ i : Fin q, A x (Function.update (Fin.tail v) i (Γ x (v 0) (v i.succ))) := by
  change _ - slotAction (E := E) q (Γ x (v 0)) (A x) (Fin.tail v) = _
  rw [slotAction_apply]
  rfl

/-- Each iteration prepends one direction. In particular slot corrections on an
earlier derivative are included when differentiating a second time. -/
def covJet (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E [×q]→L[ℝ] ℝ) :
    (j : ℕ) → E → E [×q + j]→L[ℝ] ℝ
  | 0 => A
  | j + 1 => covDeriv Γ (covJet Γ A j)

@[simp] theorem covJet_zero (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E [×q]→L[ℝ] ℝ) :
    covJet Γ A 0 = A := rfl

theorem covJet_succ (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E [×q]→L[ℝ] ℝ) (j : ℕ) :
    covJet Γ A (j + 1) = covDeriv Γ (covJet Γ A j) := rfl

variable {Γ Γ' : E → E →L[ℝ] E →L[ℝ] E} {A A' : E → E [×q]→L[ℝ] ℝ}
    {U V s : Set E}

/-- Smooth chart coefficients and a smooth field give a smooth covariant derivative. -/
theorem contDiffOn_covDeriv (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (covDeriv Γ A) U := by
  have hd := hA.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hc := ((slotAction (E := E) q).flip.contDiff.comp_contDiffOn hA).clm_comp hΓ
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) ℝ).symm.contDiff
    |>.comp_contDiffOn (hd.sub hc)

theorem contDiffOn_covJet (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hA : ContDiffOn ℝ ∞ A U) (j : ℕ) : ContDiffOn ℝ ∞ (covJet Γ A j) U := by
  induction j with
  | zero => exact hA
  | succ j ih => exact contDiffOn_covDeriv hU hΓ ih

/-- Agreement on one side suffices for equality of the ordinary ambient derivative
at every point of that side, including a face. -/
theorem fderiv_eqOn {f g : E → F} (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hV : IsOpen V)
    (hsU : s ⊆ U) (hsV : s ⊆ V) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (h : EqOn f g s) : EqOn (fderiv ℝ f) (fderiv ℝ g) s := by
  intro x hx
  have hf' := (hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (hV.mem_nhds (hsV hx))).differentiableAt (by simp)
  rw [← fderivWithin_eq_fderiv (hs x hx) hf', ← fderivWithin_eq_fderiv (hs x hx) hg']
  exact fderivWithin_congr h (h hx)

/-- Covariant part of `st:zp-s208:cap-jets`, for covariant tensors. Extensions of
the connection and field may live on different open neighbourhoods. The conclusion
identifies multilinear maps on the full ambient model space, before taking any trace. -/
theorem covJet_eqOn (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hV : IsOpen V)
    (hsU : s ⊆ U) (hsV : s ⊆ V)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' V) (hΓeq : EqOn Γ Γ' s)
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' V) (hAeq : EqOn A A' s)
    (j : ℕ) : EqOn (covJet Γ A j) (covJet Γ' A' j) s := by
  induction j with
  | zero => exact hAeq
  | succ j ih =>
    have hd := fderiv_eqOn hs hU hV hsU hsV
      (contDiffOn_covJet hU hΓ hA j) (contDiffOn_covJet hV hΓ' hA' j) ih
    intro x hx
    rw [covJet_succ, covJet_succ, covDeriv, covDeriv, hd hx, hΓeq hx, ih hx]

end Curvature.Chart
