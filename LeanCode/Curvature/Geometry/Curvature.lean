import Curvature.Geometry.Christoffel

/-!
# Curvature in an open chart and its ambient jets

This file uses exactly the order `R(u,v,z,w) = g(R(u,v)w,z)` of
`sc:geometry:curvature-convention`. The uncurried field has four genuine
multilinear slots. Its covariant derivatives have the new direction first.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}

/-- Interchange the two inputs of a continuous bilinear map. -/
def flipOp : Lin (Lin E (Lin E F)) (Lin E (Lin E F)) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv.toContinuousLinearMap

/-- Linear map adjoining one new initial input to a tensor-valued linear map. -/
def prependSlot (q : ℕ) :
    Lin (Lin F (E [×q]→L[ℝ] ℝ)) (Lin (Lin E F) (E [×q + 1]→L[ℝ] ℝ)) :=
  let L : Lin (Lin E (E [×q]→L[ℝ] ℝ)) (E [×q + 1]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) ℝ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (Lin E F) _ _ L).comp (ContinuousLinearMap.compL ℝ E F _)

theorem prependSlot_apply (P : Lin F (E [×q]→L[ℝ] ℝ)) (L : Lin E F) (v : Fin (q + 1) → E) :
    prependSlot (E := E) (F := F) q P L v = P (L (v 0)) (Fin.tail v) := rfl

/-- A continuous bilinear form as a multilinear tensor of rank two. -/
def covTwo : Lin (Lin E (Lin E ℝ)) (E [×2]→L[ℝ] ℝ) :=
  prependSlot (E := E) (F := Lin E ℝ) 1
    (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem covTwo_apply (g : Lin E (Lin E ℝ)) (v : Fin 2 → E) :
    covTwo (E := E) g v = g (v 0) (v 1) := rfl

/-- The non-antisymmetrized quadratic term `Γ(u, Γ(v, w))`. -/
def composeGamma (Γ : Lin E (Lin E E)) : Lin E (Lin E (Lin E E)) :=
  ((ContinuousLinearMap.compL ℝ E E E).precompR E |>.flip) Γ |>.comp Γ

theorem composeGamma_apply (Γ : Lin E (Lin E E)) (u v w : E) :
    composeGamma Γ u v w = Γ u (Γ v w) := rfl

/-- The curvature operator `(u,v) ↦ R(u,v)` in constant directions. -/
def curvatureOp (Γ : E → Lin E (Lin E E)) (x : E) : Lin E (Lin E (Lin E E)) :=
  let B : Lin E (Lin E (Lin E E)) := fderiv ℝ Γ x + composeGamma (Γ x)
  B - B.flip

/-- `sc:geometry:curvature-components`, as an equality in the full coordinate space. -/
theorem curvatureOp_apply (Γ : E → Lin E (Lin E E)) (x u v w : E) :
    curvatureOp Γ x u v w = fderiv ℝ Γ x u v w + Γ x u (Γ x v w) -
      (fderiv ℝ Γ x v u w + Γ x v (Γ x u w)) := rfl

theorem contDiffOn_curvatureOp {Γ : E → Lin E (Lin E E)} {U : Set E}
    (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (curvatureOp Γ) U := by
  let L : Lin (Lin E (Lin E E)) (Lin (Lin E E) (Lin E (Lin E E))) :=
    (ContinuousLinearMap.compL ℝ E E E).precompR E |>.flip
  have hb := (hΓ.fderiv_of_isOpen hU (m := ∞) (by simp)).add
    ((L.contDiff.comp_contDiffOn hΓ).clm_comp hΓ)
  exact hb.sub ((flipOp (E := E) (F := Lin E E)).contDiff.comp_contDiffOn hb)

/-- Lower the output of an endomorphism. The observer sees the test vector first
and the acted-upon vector second in the last pair of curvature slots. -/
def lowerEnd (g : Lin E (Lin E ℝ)) : Lin (Lin E E) (E [×2]→L[ℝ] ℝ) :=
  (covTwo (E := E)).comp <| (flipOp (E := E) (F := ℝ)).comp
    (ContinuousLinearMap.compL ℝ E E (Lin E ℝ) g)

theorem lowerEnd_apply (g : Lin E (Lin E ℝ)) (L : Lin E E) (v : Fin 2 → E) :
    lowerEnd g L v = g (L (v 1)) (v 0) := rfl

/-- All-covariant curvature in this chart, `st:geometry:curvature-def`. -/
def curvature (g : E → Lin E (Lin E ℝ)) (x : E) : E [×4]→L[ℝ] ℝ :=
  prependSlot (E := E) (F := Lin E (Lin E E)) 3
    (prependSlot (E := E) (F := Lin E E) 2 (lowerEnd (g x))) (curvatureOp (christoffel g) x)

theorem curvature_apply (g : E → Lin E (Lin E ℝ)) (x : E) (v : Fin 4 → E) :
    curvature g x v = g x (curvatureOp (christoffel g) x (v 0) (v 1) (v 3)) (v 2) := rfl

/-- The ambient curvature jet has `4 + j` slots even when evaluated at a face. -/
def curvatureJet (g : E → Lin E (Lin E ℝ)) (j : ℕ) : E → E [×4 + j]→L[ℝ] ℝ :=
  covJet (christoffel g) (curvature g) j

variable [CompleteSpace E] {g g' : E → Lin E (Lin E ℝ)} {U V s : Set E}

theorem IsMetricOn.smooth_curvature (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (curvature g) U := by
  have hR := contDiffOn_curvatureOp hg.isOpen hg.smooth_christoffel
  let L := (covTwo (E := E)).comp (flipOp (E := E) (F := ℝ))
  have hL : ContDiffOn ℝ ∞ (fun _ : E => L) U := contDiffOn_const
  let compose : Lin (Lin E (Lin E ℝ)) (Lin (Lin E E) (Lin E (Lin E ℝ))) :=
    ContinuousLinearMap.compL ℝ E E (Lin E ℝ)
  have hl : ContDiffOn ℝ ∞ (fun y => lowerEnd (g y)) U :=
    hL.clm_comp (compose.contDiff.comp_contDiffOn hg.smooth)
  have h₃ := (prependSlot (E := E) (F := Lin E E) 2).contDiff.comp_contDiffOn hl
  have h₄ := (prependSlot (E := E) (F := Lin E (Lin E E)) 3).contDiff.comp_contDiffOn h₃
  exact h₄.clm_apply hR

theorem IsMetricOn.smooth_curvatureJet (hg : IsMetricOn g U) (j : ℕ) :
    ContDiffOn ℝ ∞ (curvatureJet g j) U :=
  contDiffOn_covJet hg.isOpen hg.smooth_christoffel hg.smooth_curvature j

/-- The value of the curvature at a face does not depend on the open extension of
the metric. -/
theorem IsMetricOn.curvature_eqOn (hg : IsMetricOn g U) (hg' : IsMetricOn g' V)
    (hs : UniqueDiffOn ℝ s) (hsU : s ⊆ U) (hsV : s ⊆ V) (he : EqOn g g' s) :
    EqOn (curvature g) (curvature g') s := by
  have hΓ := hg.christoffel_eqOn hg' hs hsU hsV he
  have hd := fderiv_eqOn hs hg.isOpen hg'.isOpen hsU hsV
    hg.smooth_christoffel hg'.smooth_christoffel hΓ
  intro x hx
  rw [curvature, curvature, curvatureOp, curvatureOp, hΓ hx, hd hx, he hx]

/-- The extension-independence assertion of `st:zp-s208:cap-jets` for the whole
curvature hierarchy. All `4 + j` inputs are ambient. No field equations are required
on either side, in particular none on the extended side of the face. -/
theorem IsMetricOn.curvatureJet_eqOn (hg : IsMetricOn g U) (hg' : IsMetricOn g' V)
    (hs : UniqueDiffOn ℝ s) (hsU : s ⊆ U) (hsV : s ⊆ V) (he : EqOn g g' s)
    (j : ℕ) : EqOn (curvatureJet g j) (curvatureJet g' j) s :=
  hg.covJet_eqOn hg' hs hsU hsV he hg.smooth_curvature hg'.smooth_curvature
    (hg.curvature_eqOn hg' hs hsU hsV he) j

end Curvature.Chart
