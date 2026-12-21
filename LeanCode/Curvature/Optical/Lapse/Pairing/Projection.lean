import Curvature.Geometry.NormalFoliation.Block

/-!
# Orthogonal projection onto a positive subbundle

For `st:xb-109:metric-pairings` the ambient form need not be
positive. Work in a local subbundle frame, written as an injective
linear map. Invert the positive Gram form there. Uniqueness of the
orthogonal projection gives agreement on overlaps.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Chart (Form)
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : Form E} {j : V →L[ℝ] E} {k : W →L[ℝ] E}

def project (G : Form E) (j : V →L[ℝ] E) (v : E) :=
  j ((pullForm j G).inverse ((G v).comp j))

def Positive (G : Form E) (j : V →L[ℝ] E) : Prop :=
  ∀ v, v ≠ 0 → 0 < G (j v) (j v)

namespace Positive

variable (h : Positive G j)
include h

theorem invertible : (pullForm j G).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v huv
  by_contra hn
  have H := h _ (sub_ne_zero.mpr hn)
  change 0 < pullForm j G (u-v) (u-v) at H
  rw [map_sub (pullForm j G),huv,sub_self,zero_apply] at H
  exact lt_irrefl _ H

theorem project_pair (x : E) (v : V) : G (project G j x) (j v) = G x (j v) :=
  DFunLike.congr_fun (h.invertible.self_apply_inverse ((G x).comp j)) v

theorem project_eq {x : E} (hx : x ∈ range j) : project G j x = x := by
  obtain ⟨v,rfl⟩ := hx
  exact congrArg j (h.invertible.inverse_apply_self v)

theorem project_unique {x y : E} (hy : y ∈ range j)
    (he : ∀ z ∈ range j, G y z = G x z) : y = project G j x := by
  obtain ⟨v,rfl⟩ := hy
  unfold project
  apply congrArg j
  apply h.invertible.injective
  rw [h.invertible.self_apply_inverse]
  exact ContinuousLinearMap.ext fun w => he (j w) (mem_range_self w)

theorem agree (hk : Positive G k) (he : range j = range k) : project G j = project G k := by
  funext x
  apply hk.project_unique
  · rw [← he]; exact mem_range_self _
  · rw [← he]
    rintro _ ⟨v,rfl⟩
    exact h.project_pair x v

theorem projected_pair (hs : ∀ v w, G v w = G w v)
    {u v : E} (hu : u ∈ range j) (hv : v ∈ range j) (a b : E) :
    G a v + G u b = G (project G j a) v + G u (project G j b) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [h.project_pair,hs (j x) b,hs (j x) (project _ _ _),h.project_pair]

end Positive

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Form E} {J : X → V →L[ℝ] E} {U : Set X}

theorem project_smooth (hg : ContDiffOn ℝ ∞ g U) (hj : ContDiffOn ℝ ∞ J U)
    (hp : ∀ x ∈ U, Positive (g x) (J x))
    {f : X → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => project (g x) (J x) (f x)) U := by
  letI := FiniteDimensional.complete ℝ V
  have hh : ContDiffOn ℝ ∞ (fun x => pullForm (J x) (g x)) U := by
    let L : (V →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.flipₗᵢ ℝ V E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    let P : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    refine (P.contDiff.comp_contDiffOn
      ((L.contDiff.comp_contDiffOn (hg.clm_comp hj)).clm_comp hj)).congr ?_
    intro x _
    ext u v
    rfl
  have hi : ContDiffOn ℝ ∞ (fun x => (pullForm (J x) (g x)).inverse) U := by
    intro x hx
    have H := ((hp x hx).invertible.contDiffAt_map_inverse (n := ∞))
    exact H.comp_contDiffWithinAt x (hh x hx)
  exact hj.clm_apply (hi.clm_apply ((hg.clm_apply hf).clm_comp hj))

end Curvature.Optical.Lapse
