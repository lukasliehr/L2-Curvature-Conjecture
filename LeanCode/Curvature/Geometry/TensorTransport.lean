import Curvature.Geometry.ChartChange

/-!
# Transport of covariant tensors and all their jets

A change of chart acts simultaneously in every ambient slot. Differentiating the
moving vectors in a tensor produces one second derivative per input, exactly
cancelled by the Hessian terms in the connection transformation rule.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature.Chart.MetricPullbackOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {s U : Set E} {V : Set F} {q : ℕ}
    {g : E → Lin E (Lin E ℝ)} {h : F → Lin F (Lin F ℝ)}
    {f : E → F} (P : MetricPullbackOn f g h s U V)
    {A : E → E [×q]→L[ℝ] ℝ} {B : F → F [×q]→L[ℝ] ℝ}

include P

/-- Differentiate a tensor pullback, before the connection corrections. -/
theorem tensor_deriv (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B V)
    (he : ∀ y ∈ s, ∀ v, A y v = B (f y) (fun i => fderiv ℝ f y (v i)))
    (hx : x ∈ s) (u : E) (v : Fin q → E) :
    fderiv ℝ A x u v =
      fderiv ℝ B (f x) (fderiv ℝ f x u) (fun i => fderiv ℝ f x (v i)) +
      ∑ i, B (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (fderiv ℝ (fderiv ℝ f) x u (v i))) := by
  have hdA := ((hA.contDiffAt (P.source.isOpen.mem_nhds
    (P.subset hx))).differentiableAt (by simp)).hasFDerivAt
  have hdB := ((hB.contDiffAt (P.target.isOpen.mem_nhds
    (P.mapsTo hx))).differentiableAt (by simp)).hasFDerivAt
  have hdf := ((P.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  have hddf := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have hl := hdA.continuousMultilinear_apply_const v
  have hr := (hdB.comp x hdf).continuousMultilinearMap_apply
    (g := fun i y => fderiv ℝ f y (v i)) (fun i => hasFDerivAt_eval hddf (v i))
  have hd := hasFDerivAt_unique_on (P.unique x hx) hx hl hr (fun y hy => he y hy v)
  have hu := DFunLike.congr_fun hd u
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply] at hu
  exact hu

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Every input correction decomposes into the corresponding target correction
and the term from differentiating that input. -/
theorem tensor_correction
    (he : ∀ y ∈ s, ∀ v, A y v = B (f y) (fun i => fderiv ℝ f y (v i)))
    (hx : x ∈ s) (u : E) (v : Fin q → E) (i : Fin q) :
    A x (Function.update v i (christoffel g x u (v i))) =
      B (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (fderiv ℝ (fderiv ℝ f) x u (v i))) +
      B (f x) (Function.update (fun j => fderiv ℝ f x (v j)) i
        (christoffel h (f x) (fderiv ℝ f x u) (fderiv ℝ f x (v i)))) := by
  rw [he x hx, ← ContinuousMultilinearMap.map_update_add, ← P.christoffel_map hx]
  congr 1
  funext j
  exact Function.apply_update (fun _ z => fderiv ℝ f x z) v i _ j

/-- Connection corrections and moving-input terms cancel in the covariant
derivative. The result holds directly at the cap. -/
theorem covDeriv_map (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B V)
    (he : ∀ y ∈ s, ∀ v, A y v = B (f y) (fun i => fderiv ℝ f y (v i)))
    (hx : x ∈ s) (v : Fin (q + 1) → E) :
    covDeriv (christoffel g) A x v =
      covDeriv (christoffel h) B (f x) (fun i => fderiv ℝ f x (v i)) := by
  rw [covDeriv_apply, covDeriv_apply, P.tensor_deriv hA hB he hx]
  have hc := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => P.tensor_correction he hx (v 0) (Fin.tail v) i)
  rw [Finset.sum_add_distrib] at hc
  change _ - (∑ i : Fin q, A x (Function.update (Fin.tail v) i
    (christoffel g x (v 0) (Fin.tail v i)))) = _
  rw [hc, ← sub_sub, add_sub_cancel_right]
  rfl

/-- Transport the whole covariant hierarchy. For positive order the inductive
step acts on all previous differentiation directions as well as the original slots. -/
theorem covJet_map (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B V)
    (he : ∀ y ∈ s, ∀ v, A y v = B (f y) (fun i => fderiv ℝ f y (v i))) (j : ℕ) :
    ∀ x ∈ s, ∀ v, covJet (christoffel g) A j x v =
      covJet (christoffel h) B j (f x) (fun i => fderiv ℝ f x (v i)) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ F
  induction j with
  | zero => exact he
  | succ j ih =>
    intro x hx v
    exact P.covDeriv_map (contDiffOn_covJet P.source.isOpen P.source.smooth_christoffel hA j)
      (contDiffOn_covJet P.target.isOpen P.target.smooth_christoffel hB j) ih hx v

end Curvature.Chart.MetricPullbackOn
