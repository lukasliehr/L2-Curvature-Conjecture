import Curvature.Geometry.Covariant
import Mathlib.Tactic.Ring

/-!
# Levi-Civita coefficients in a chart

The algebra is valid for nondegenerate symmetric forms of any signature. In a finite
dimensional chart the map `g : Lin E (Lin E ℝ)` is the index-lowering map and
`g.inverse` raises an index. No positive definite inner product on spacetime is used.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Chart

/-- Real continuous linear maps with their normed space instances. This abbreviation
keeps the instance paths uniform for iterated spaces of continuous linear maps. -/
abbrev Lin (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →L[ℝ] Y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth metric in a single open chart, of any signature. -/
structure IsMetricOn (g : E → Lin E (Lin E ℝ)) (U : Set E) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ g U
  symm : ∀ x ∈ U, ∀ u v, g x u v = g x v u
  invertible : ∀ x ∈ U, (g x).IsInvertible

variable {g g' : E → Lin E (Lin E ℝ)} {U V s : Set E} {x : E}

theorem IsMetricOn.mono (hg : IsMetricOn g U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsMetricOn g V :=
  ⟨hV, hg.smooth.mono hVU, fun x hx => hg.symm x (hVU hx),
    fun x hx => hg.invertible x (hVU hx)⟩

/-- Smoothness of the inverse metric in an open chart. -/
theorem IsMetricOn.smooth_inverse [CompleteSpace E] (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (fun x => (g x).inverse) U := by
  apply hg.isOpen.contDiffOn_iff.mpr
  intro x hx
  exact (hg.invertible x hx).contDiffAt_map_inverse.comp x
    (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx))

/-- The directional derivative of a symmetric metric is symmetric in its last two slots. -/
theorem IsMetricOn.fderiv_symm (hg : IsMetricOn g U) (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w = fderiv ℝ g x u w v := by
  let L : Lin (Lin E (Lin E ℝ)) (Lin E (Lin E ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : g =ᶠ[𝓝 x] (L ∘ g) := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy
    exact ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => hg.symm y hy a b
  have hd := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he' : fderiv ℝ g x = L.comp (fderiv ℝ g x) :=
    (he.fderiv_eq (𝕜 := ℝ)).trans (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun D : Lin E (Lin E (Lin E ℝ)) => D u v w) he'

/-- The right hand side of the Koszul formula on constant fields, before raising
the output index. -/
def koszul (d : Lin E (Lin E (Lin E ℝ))) : Lin E (Lin E (Lin E ℝ)) :=
  let L : Lin (Lin E (Lin E ℝ)) (Lin E (Lin E ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let f : Lin E (Lin E (Lin E ℝ)) := d.flip
  (1 / 2 : ℝ) • (d + f - L.comp f)

theorem koszul_apply (d : Lin E (Lin E (Lin E ℝ))) (u v w : E) :
    koszul d u v w = (1 / 2 : ℝ) * (d u v w + d v u w - d w u v) := rfl

/-- Part 2, equation `sc:geometry:christoffel`. The output is a genuine bilinear
operator on the full ambient coordinate model. -/
def christoffel (g : E → Lin E (Lin E ℝ)) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (Lin E ℝ) E (g x).inverse).comp
    (koszul (fderiv ℝ g x))

theorem christoffel_apply (g : E → Lin E (Lin E ℝ)) (x u v : E) :
    christoffel g x u v = (g x).inverse (koszul (fderiv ℝ g x) u v) := rfl

theorem IsMetricOn.christoffel_lower (hg : IsMetricOn g U) (hx : x ∈ U) (u v w : E) :
    g x (christoffel g x u v) w =
      (1 / 2 : ℝ) * (fderiv ℝ g x u v w + fderiv ℝ g x v u w - fderiv ℝ g x w u v) := by
  rw [christoffel_apply, (hg.invertible x hx).self_apply_inverse, koszul_apply]

/-- The Christoffel coefficients of the Levi-Civita connection are smooth. -/
theorem IsMetricOn.smooth_christoffel [CompleteSpace E] (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (christoffel g) U := by
  have hd := hg.smooth.fderiv_of_isOpen hg.isOpen (m := ∞) (by simp)
  let L' : Lin (Lin E (Lin E (Lin E ℝ))) (Lin E (Lin E (Lin E ℝ))) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (Lin E ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := L'.contDiff.comp_contDiffOn hd
  let L : Lin (Lin E (Lin E ℝ)) (Lin E (Lin E ℝ)) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun _ : E => L) U := contDiffOn_const
  have hk : ContDiffOn ℝ ∞ (fun y => koszul (fderiv ℝ g y)) U :=
    ((hd.add hf).sub (hL.clm_comp hf)).const_smul (1 / 2 : ℝ)
  exact ((ContinuousLinearMap.compL ℝ E (Lin E ℝ) E).contDiff.comp_contDiffOn
    hg.smooth_inverse).clm_comp hk

/-- Torsion vanishes on constant coordinate fields. -/
theorem IsMetricOn.christoffel_symm (hg : IsMetricOn g U) (hx : x ∈ U) (u v : E) :
    christoffel g x u v = christoffel g x v u := by
  apply (hg.invertible x hx).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [hg.christoffel_lower hx, hg.christoffel_lower hx, hg.fderiv_symm hx w u v, add_comm]

/-- Metric compatibility on constant coordinate fields. -/
theorem IsMetricOn.compatible (hg : IsMetricOn g U) (hx : x ∈ U) (u v w : E) :
    fderiv ℝ g x u v w =
      g x (christoffel g x u v) w + g x v (christoffel g x u w) := by
  rw [hg.symm x hx v, hg.christoffel_lower hx, hg.christoffel_lower hx, hg.fderiv_symm hx u w v]
  ring

/-- Torsion-freeness and metric compatibility determine the coefficients uniquely.
This statement only concerns the value of the connection in this chart at `x`. -/
theorem IsMetricOn.christoffel_unique (hg : IsMetricOn g U) (hx : x ∈ U)
    (Γ : E →L[ℝ] E →L[ℝ] E) (hT : ∀ u v, Γ u v = Γ v u)
    (hC : ∀ u v w, fderiv ℝ g x u v w = g x (Γ u v) w + g x v (Γ u w)) :
    Γ = christoffel g x := by
  ext u v
  apply (hg.invertible x hx).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [hg.christoffel_lower hx, hC, hC, hC, hT v u, hT w u, hT w v,
    hg.symm x hx v (Γ u w), hg.symm x hx u (Γ v w)]
  ring

/-- The coefficient values on the original side depend only on that side. -/
theorem IsMetricOn.christoffel_eqOn (hg : IsMetricOn g U) (hg' : IsMetricOn g' V)
    (hs : UniqueDiffOn ℝ s) (hsU : s ⊆ U) (hsV : s ⊆ V) (he : EqOn g g' s) :
    EqOn (christoffel g) (christoffel g') s := by
  have hd := fderiv_eqOn hs hg.isOpen hg'.isOpen hsU hsV hg.smooth hg'.smooth he
  intro y hy
  rw [christoffel, christoffel, he hy, hd hy]

/-- Extension independence for every covariant iterate of any covariant field,
with the Levi-Civita coefficients computed from each metric extension separately. -/
theorem IsMetricOn.covJet_eqOn [CompleteSpace E] (hg : IsMetricOn g U) (hg' : IsMetricOn g' V)
    (hs : UniqueDiffOn ℝ s) (hsU : s ⊆ U) (hsV : s ⊆ V) (he : EqOn g g' s)
    {q : ℕ} {A A' : E → E [×q]→L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' V) (hAeq : EqOn A A' s)
    (j : ℕ) : EqOn (covJet (christoffel g) A j) (covJet (christoffel g') A' j) s :=
  Chart.covJet_eqOn hs hg.isOpen hg'.isOpen hsU hsV hg.smooth_christoffel
    hg'.smooth_christoffel (hg.christoffel_eqOn hg' hs hsU hsV he) hA hA' hAeq j

end Curvature.Chart
