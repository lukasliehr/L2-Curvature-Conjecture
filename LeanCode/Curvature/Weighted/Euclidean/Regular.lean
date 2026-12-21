import Curvature.Weighted.Euclidean.Trace

/-!
# Unweighted Hessian and differentiated equation

For `sc:weighted-elliptic:euclidean`, specialize the quotient estimate
to the identity matrix and scalar right-hand side −f. Retain the tests
in the entire homogeneous space for the weighted estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


open scoped Matrix.Norms.Frobenius

variable {u : Energy} {f : X → ℝ} {H : X → Hess}

structure Regular (u : Energy) (f : X → ℝ) (H : X → Hess) : Prop where
  mem : MemLp H 2 volume
  weak : HasWeakGradient ⊤ u.gradient H
  commute : ∀ i, HasWeakGradient ⊤ (fun x => u.gradient x i) (fun x => H x i)
  trace : Elliptic.laplacian H =ᵐ[volume] f
  identity : ∀ i (v : Energy),
    (∫ x, ⟪H x i, v.gradient x⟫) = ∫ x, f x * (v.gradient x) i

private theorem elliptic_one : Ellipticity (fun _ => 1) 1 1 0 where
  smooth := contDiff_const
  symm _ := Matrix.isSymm_one
  lower := zero_lt_one
  order := le_rfl
  nonneg := le_rfl
  bounds x v := by rw [euclideanOperator_one,real_inner_self_eq_norm_sq,one_mul]; exact ⟨le_rfl,le_rfl⟩
  partial_bound i := by
    refine Eventually.of_forall fun x => ?_
    have he : euclideanOperator (0 : Elliptic.Mat) = 0 := by
      ext v j
      simp [euclideanOperator_apply]
    simp [Elliptic.DifferenceQuotient.coord,he]

private theorem act_one (G : X → X) : act (fun _ => 1) G = G :=
  funext fun _ => euclideanOperator_one _

private theorem act_derivative (i : Fin 3) (G : X → X) :
    act (Elliptic.DifferenceQuotient.coord i (fun _ => 1)) G = 0 := by
  ext x j
  simp [act,Elliptic.DifferenceQuotient.coord,euclideanOperator_apply]

theorem Equation.regular (he : Equation u.gradient f) (hf : MemLp f 2 volume) :
    ∃ H, Regular u f H := by
  let r := hf.neg.toLp _
  let F : Elliptic.H1 ℝ X := 0
  have hr : ⇑r =ᵐ[volume] -f := hf.neg.coeFn_toLp
  have hv : ⇑F.value =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
  have hD : ⇑F.gradient =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
  have hE : Elliptic.QuotientEnergy.Equation (fun _ => 1) u.gradient r F.value := by
    intro φ
    rw [act_one,he φ]
    have hz : (∫ x, ⟪F.value x,classicalGradient φ x⟫) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hv] with x hx
      simp [hx]
    rw [hz,sub_zero,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    simp [hx]
  obtain ⟨D,h⟩ := quotient_energy (u := u) (F := F) (r := r) elliptic_one hE
  have hd : HasWeakGradient ⊤ u.gradient D.gradient := by rw [← h.gradient]; exact D.weak
  refine ⟨D.gradient,Lp.memLp _,hd,h.commute,(trace_iff hf (Lp.memLp _) hd).mp he,?_⟩
  intro i v
  have h₁ := h.identity i v
  simp only [act_one,act_derivative,Pi.zero_apply,add_zero] at h₁
  have hz : (∫ x, ⟪rowD F i x,v.gradient x⟫) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hD] with x hx
    simp [rowD,hx]
  rw [hz,sub_zero,← integral_neg] at h₁
  refine h₁.trans (integral_congr_ae ?_)
  filter_upwards [hr] with x hx
  simp [hx]

end Curvature.Weighted.Euclidean
