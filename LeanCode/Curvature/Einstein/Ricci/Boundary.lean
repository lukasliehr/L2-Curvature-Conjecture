import Curvature.Einstein.Ricci.Within

/-!
# Continuation of the Ricci identities from the interior

For `st:einstein-a:ricci` (5), the coordinate formulas on any
uniquely differentiable side extend to its included faces by continuity
of their terms. The reduced equation itself is an equivalence at each
point, including a face.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)

variable {g : X → Sym 4} {D : Set X} {x : X}
    (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)

include hu hc hg hd

theorem ricci_connectionWithin (hx : x ∈ D) (i j : Fin 4) :
    ricciWithin D g x i j =
      (∑ k, fderivWithin ℝ (ΓWithin D g k i j) D x (axis k)) -
      (∑ k, fderivWithin ℝ (ΓWithin D g k i k) D x (axis j)) +
      (∑ k, ∑ a, ΓWithin D g k k a x * ΓWithin D g a i j x) -
      (∑ k, ∑ a, ΓWithin D g k j a x * ΓWithin D g a i k x) := by
  let f := fun y => ricciWithin D g y i j
  let r := fun y =>
    (∑ k, fderivWithin ℝ (ΓWithin D g k i j) D y (axis k)) -
    (∑ k, fderivWithin ℝ (ΓWithin D g k i k) D y (axis j)) +
    (∑ k, ∑ a, ΓWithin D g k k a y * ΓWithin D g a i j y) -
    (∑ k, ∑ a, ΓWithin D g k j a y * ΓWithin D g a i k y)
  let c := ΓWithin_smooth hu hg hd
  let p := ΓWithin_partial_smooth hu hg hd
  have hr : ContDiffOn ℝ ∞ r D :=
    (((ContDiffOn.sum fun k _ => p k i j k).sub (ContDiffOn.sum fun k _ => p k i k j)).add
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun a _ => (c k k a).mul (c a i j))).sub
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun a _ => (c k j a).mul (c a i k))
  have he : EqOn f r (interior D) := by
    intro y hy
    simp only [f,r,ricciWithin_eq hg hd hy,ΓWithin_deriv hy,(ΓWithin_germ hy _ _ _).eq_of_nhds]
    exact ricci_connection isOpen_interior (hg.mono interior_subset)
      (hd.mono_left interior_subset) hy i j
  exact he.of_subset_closure (ricciWithin_smooth hu hg hd i j).continuousOn
    hr.continuousOn interior_subset hc hx

theorem ricci_expansionWithin (hx : x ∈ D) (i j : Fin 4) :
    ricciWithin D g x i j =
      -(1/2:ℝ) * waveWithin D g x i j +
      (1/2:ℝ) * (fderivWithin ℝ (CWithin D g j) D x (axis i) +
        fderivWithin ℝ (CWithin D g i) D x (axis j)) +
      (P (g x) (jetWithin D g x)).val i j := by
  let f := fun y => ricciWithin D g y i j
  let r := fun y => -(1/2:ℝ) * waveWithin D g y i j +
    (1/2:ℝ) * (fderivWithin ℝ (CWithin D g j) D y (axis i) +
      fderivWithin ℝ (CWithin D g i) D y (axis j)) +
    (P (g y) (jetWithin D g y)).val i j
  have hP := P_smooth (p := jetWithin D g) hg hd (jetWithin_smooth hu hg)
  have hr : ContDiffOn ℝ ∞ r D :=
    ((contDiffOn_const.mul (waveWithin_smooth hu hg hd i j)).add
      (contDiffOn_const.mul ((CWithin_partial_smooth hu hg hd j i).add
        (CWithin_partial_smooth hu hg hd i j)))).add (symmetric_entry hP i j)
  have he : EqOn f r (interior D) := by
    intro y hy
    simp only [f,r,ricciWithin_eq hg hd hy,CWithin_deriv hy,waveWithin_eq hy,jetWithin_eq hy]
    exact ricci_expansion isOpen_interior (hg.mono interior_subset)
      (hd.mono_left interior_subset) hy i j
  exact he.of_subset_closure (ricciWithin_smooth hu hg hd i j).continuousOn
    hr.continuousOn interior_subset hc hx

theorem reduced_identityWithin (hx : x ∈ D) (i j : Fin 4) :
    ricciWithin D g x i j - (1/2:ℝ) * (nablaCWithin D g x i j + nablaCWithin D g x j i) =
    -(1/2:ℝ) * (waveWithin D g x i j - (reducedSource (g x) (jetWithin D g x)).val i j) := by
  rw [ricci_expansionWithin hu hc hg hd hx,nablaCWithin,nablaCWithin,reducedSource_apply]
  simp only [CWithin,ΓWithin,christoffel_symm (g x) (jetWithin D g x) _ j i]
  ring

theorem reducedWithinAt_iff_wave (hx : x ∈ D) : reducedWithinAt D g x ↔
    ∀ i j, waveWithin D g x i j = (reducedSource (g x) (jetWithin D g x)).val i j := by
  simp only [reducedWithinAt,reduced_identityWithin hu hc hg hd hx,mul_eq_zero,sub_eq_zero]
  norm_num

theorem reduced_equationWithin_iff :
    (∀ x ∈ D, reducedWithinAt D g x) ↔ Equation D reducedSource g :=
  forall_congr' fun _ => forall_congr' fun hx => reducedWithinAt_iff_wave hu hc hg hd hx

end Curvature.Einstein
