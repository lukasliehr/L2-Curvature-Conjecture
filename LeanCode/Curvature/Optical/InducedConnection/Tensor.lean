import Curvature.Optical.InducedConnection.Chart
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

/-!
# Restriction of covariant slots

Part 10, `st:fm102-1:induced-connection`. The output space is an arbitrary
normed real vector space, in particular either real or complex scalars.
Only differentiability at the point, within the ambient side, is used.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Curvature.Optical.InducedConnection

open Chart

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ}

def KillsNormals (L : Lin E F) (h : Lin F (Lin F ℝ)) (A : F [×r]→L[ℝ] W) : Prop :=
  ∀ (i : Fin r) (v : Fin r → F), (∀ w, h (v i) (L w) = 0) → A v = 0

/-- Pull back all slots by the differential of the parametrization. -/
def pull (f : E → F) (A : F → F [×r]→L[ℝ] W) (x : E) : E [×r]→L[ℝ] W :=
  (A (f x)).compContinuousLinearMap (fun _ => fderiv ℝ f x)

theorem pull_apply (f : E → F) (A : F → F [×r]→L[ℝ] W) (x : E) (v : Fin r → E) :
    pull f A x v = A (f x) (fun i => fderiv ℝ f x (v i)) := rfl

/-- The slot rule of Part 2, evaluated on one direction and the old slots.
Use the full ambient derivative within the domain of the chart. -/
def slots (g : E → Lin E (Lin E ℝ)) (A : E → E [×r]→L[ℝ] W) (S : Set E)
    (x u : E) (v : Fin r → E) : W :=
  fderivWithin ℝ A S x u v -
    ∑ i, A x (Function.update v i (christoffel g x u (v i)))

theorem slots_real (g : E → Lin E (Lin E ℝ)) (A : E → E [×r]→L[ℝ] ℝ)
    (x : E) (v : Fin (r + 1) → E) :
    slots g A univ x (v 0) (Fin.tail v) = covDeriv (christoffel g) A x v := by
  rw [slots, fderivWithin_univ, covDeriv_apply]
  rfl

namespace InChart

variable {x : E} {U : Set E} {V S : Set F}
    {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {f : E → F} (P : InChart f g h U V) {A : F → F [×r]→L[ℝ] W}

include P

theorem differentiable_pull (hx : x ∈ U) (hs : ∀ᶠ y in 𝓝 x, f y ∈ S)
    (hA : DifferentiableWithinAt ℝ A S (f x)) :
    DifferentiableAt ℝ (pull f A) x := by
  have hd := hA.hasFDerivWithinAt.comp_hasFDerivAt x
    ((P.smooth_at hx).differentiableAt (by simp)).hasFDerivAt hs
  exact hd.differentiableAt.continuousMultilinearMapCompContinuousLinearMap
    (g := fun (_ : Fin r) => fderiv ℝ f) (fun _ => (P.smooth_df hx).differentiableAt (by simp))

theorem pull_deriv (hx : x ∈ U) (hs : ∀ᶠ y in 𝓝 x, f y ∈ S)
    (hA : DifferentiableWithinAt ℝ A S (f x)) (u : E) (v : Fin r → E) :
    fderiv ℝ (pull f A) x u v =
      fderivWithin ℝ A S (f x) (fderiv ℝ f x u) (fun i => fderiv ℝ f x (v i)) +
      ∑ i, A (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (fderiv ℝ (fderiv ℝ f) x u (v i))) := by
  have hd := hA.hasFDerivWithinAt.comp_hasFDerivAt x
    ((P.smooth_at hx).differentiableAt (by simp)).hasFDerivAt hs
  have hdf := ((P.smooth_df hx).differentiableAt (by simp)).hasFDerivAt
  have hl := (P.differentiable_pull hx hs hA).hasFDerivAt.continuousMultilinear_apply_const v
  have hr := hd.continuousMultilinearMap_apply (g := fun i y => fderiv ℝ f y (v i))
    (fun i => hasFDerivAt_eval hdf (v i))
  have hu := DFunLike.congr_fun (hl.unique hr) u
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply] at hu
  exact hu

/-- Vanishing on a normal input removes the difference between the
ambient and the lifted intrinsic connection in that slot. -/
theorem correction (hx : x ∈ U)
    (hn : KillsNormals (fderiv ℝ f x) (h (f x)) (A (f x))) (u : E)
    (v : Fin r → E) (i : Fin r) :
    pull f A x (Function.update v i (christoffel g x u (v i))) =
      A (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (fderiv ℝ (fderiv ℝ f) x u (v i))) +
      A (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x (v i)))) := by
  let Z := fderiv ℝ (fderiv ℝ f) x u (v i) +
    christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x (v i))
  have he := hn i (Function.update (fun j => fderiv ℝ f x (v j)) i
    (Z - fderiv ℝ f x (christoffel g x u (v i)))) (by
      intro w
      rw [Function.update_self, ← P.project_christoffel hx]
      exact P.normal hx Z w)
  rw [ContinuousMultilinearMap.map_update_sub, sub_eq_zero] at he
  rw [pull_apply, ← ContinuousMultilinearMap.map_update_add, he]
  congr 1
  funext j
  exact Function.apply_update (fun _ z => fderiv ℝ f x z) v i _ j

/-- Both tensor identities include rank zero. In fact the normal-slot
hypothesis is needed at the point of evaluation alone. -/
theorem tensor (hx : x ∈ U) (hs : ∀ᶠ y in 𝓝 x, f y ∈ S)
    (hA : DifferentiableWithinAt ℝ A S (f x))
    (hn : KillsNormals (fderiv ℝ f x) (h (f x)) (A (f x))) (u : E)
    (v : Fin r → E) :
    slots g (pull f A) univ x u v =
      slots h A S (f x) (fderiv ℝ f x u) (fun j => fderiv ℝ f x (v j)) := by
  rw [slots, slots, fderivWithin_univ, P.pull_deriv hx hs hA]
  have hc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => P.correction hx hn u v i)
  rw [Finset.sum_add_distrib] at hc
  rw [hc, ← sub_sub, add_sub_cancel_right]

theorem covDeriv_pull {A : F → F [×r]→L[ℝ] ℝ} (hx : x ∈ U)
    (hA : DifferentiableAt ℝ A (f x))
    (hn : KillsNormals (fderiv ℝ f x) (h (f x)) (A (f x))) (v : Fin (r + 1) → E) :
    covDeriv (christoffel g) (pull f A) x v =
      covDeriv (christoffel h) A (f x) (fun i => fderiv ℝ f x (v i)) := by
  rw [← slots_real, ← slots_real]
  exact P.tensor hx (S := univ) (Eventually.of_forall fun _ => mem_univ _)
    hA.differentiableWithinAt hn (v 0) (Fin.tail v)

end InChart

end Curvature.Optical.InducedConnection
