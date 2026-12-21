import Curvature.Einstein.Cap.Normal.Basic
import Curvature.Geometry.HalfSpaceInverse

/-!
# The sign of the clock in a boundary chart

Both weak inequalities follow from the half-space monotonicity
lemma. This identifies the open side as well as the closed side.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal

open Sobolev (axis)

theorem reversed_inverse {O : Set X} {f : X → X}
    (ho : IsOpen O) (hz : 0 ∈ O) (hs : ContDiffOn ℝ ∞ f O)
    (hf : ∀ x ∈ O, x 0 = 0 → f x 0 = 0)
    (hi : Function.Injective (fderiv ℝ f 0))
    (hn : fderiv ℝ f 0 (axis 0) 0 < 0) :
    ∃ Z : OpenPartialHomeomorph X X, ⇑Z = f ∧ 0 ∈ Z.source ∧ Z.source ⊆ O ∧
      ContDiffOn ℝ ∞ Z Z.source ∧ ContDiffOn ℝ ∞ Z.symm Z.target ∧
      (∀ x ∈ Z.source, 0 ≤ Z x 0 ↔ x 0 ≤ 0) ∧ (∀ x ∈ Z.source, 0 < Z x 0 ↔ x 0 < 0) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  let n : X := axis 0
  have he : L n = 1 := by change axis (0 : Fin 4) 0 = 1; simp [axis]
  have hd : fderiv ℝ (-f) 0 = -fderiv ℝ f 0 := by
    exact ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
  have hh : 0 < L (fderiv ℝ (-f) 0 n) := by rw [hd]; exact neg_pos.mpr hn
  obtain ⟨U,hu,h₀,hm,h₁⟩ := halfSpace_sign he (map_zero L) ho hz hs.neg
    (by intro x hx ht; exact neg_eq_zero.mpr (hf x hx ht)) hh
  have he' : (-L) (-n) = 1 := by simp [he]
  have hh' : 0 < (-L) (fderiv ℝ (-f) 0 (-n)) := by simpa using hh
  obtain ⟨V,hv,h₀',_,h₂⟩ := halfSpace_sign he' (map_zero (-L)) ho hz hs.neg
    (by
      intro x hx ht
      rw [neg_apply,neg_eq_zero] at ht ⊢
      exact neg_eq_zero.mpr (hf x hx ht)) hh'
  have sub : U ∩ V ⊆ O := inter_subset_left.trans hm
  obtain ⟨Z,hZ,hz',hsub,hs',hi'⟩ := smoothLocalInverse_of_injective
    (hu.inter hv) ⟨h₀,h₀'⟩ (hs.mono sub) (by simp) hi
  refine ⟨Z,hZ,hz',hsub.trans sub,hs',hi',?_,?_⟩
  · intro x hx
    have H := h₂ x (hsub hx).2
    rw [hZ]
    simpa only [neg_apply,Pi.neg_apply,map_neg,neg_neg,neg_nonneg] using! H
  · intro x hx
    have H := h₁ x (hsub hx).1
    rw [hZ]
    simpa only [Pi.neg_apply,map_neg,neg_nonneg,not_le] using! not_congr H

end Curvature.Einstein.Cap.Normal
