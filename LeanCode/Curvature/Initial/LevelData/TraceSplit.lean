import Curvature.Initial.LevelData.Traces

/-!
# Splitting the scalar Laplacian

The trace of an arbitrary ambient form is the sum of its tangential
trace and the normal component. Removing one rank-one map reduces the
claim to cyclicity for maps with image in the tangent plane.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions

/-- Agreement of tensor contraction with the trace of the raised form. -/
theorem tensor_trace {g : BilinearField I M} (h : IsRiemannian I g) (p : M)
    (T : Tensor (TangentSpace I p) 0 2) :
    letI := tangent_finite I p
    Tensor.scalarEquiv _ (tracePair (h.flat p) T) =
      LinearMap.trace ℝ _ ((h.flat p).symm.toLinearMap.comp (Optical.bilinear T)) := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := h.exists_ortho p
  have H : (Matrix.of fun i j => h.flat p (e i) (e j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact he i j
  rw [← Tensor.scalar_component e _ Fin.elim0 Fin.elim0, tracePair_components _ e (h.symm p),
    H, Matrix.inv_eq_left_inv (Matrix.one_mul _), LinearMap.trace_eq_matrix_trace ℝ e]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he.coord, Tensor.components_eq_evaluate]
  change _ = g p ((h.flat p).symm (Optical.bilinear T (e i))) (e i)
  rw [h.sharp_apply, Optical.bilinear_apply]
  have hw : e ∘ Fin.cons i (Fin.cons i Fin.elim0) = ![e i, e i] := by
    funext j
    fin_cases j <;> rfl
  rw [Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0, hw]

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

variable (s : ℝ)

theorem trace_split (x : level U u s) (A : LinearMap.BilinForm ℝ (TangentSpace I x.val)) :
    letI := (D.embedded s).charted
    ∀ B : Module.End ℝ (TangentSpace J x),
      (∀ v w, A (D.incl s x v) (D.incl s x w) = D.gamma s x (B v) w) →
      LinearMap.trace ℝ _ ((D.metric.flat x.val).symm.toLinearMap.comp A) =
        LinearMap.trace ℝ _ B + A (normal g u x.val) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite I x.val
  intro B hB
  let n := normal g u x.val
  let F := (D.metric.flat x.val).symm.toLinearMap.comp A
  let L := (A.flip n).smulRight n
  let A' := (D.metric.flat x.val).toLinearMap.comp (F - L)
  have he (v w) : A' v w = A v w - A v n * g x.val n w := by
    change g x.val ((D.metric.flat x.val).symm (A v) - A v n • n) w = _
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, D.metric.sharp_apply]
  have h₀ (v) : A' v n = 0 := by
    rw [he, D.unit x.property.1, mul_one, sub_self]
  have h₁ (v w) : A' (D.incl s x v) (D.incl s x w) = D.gamma s x (B v) w := by
    rw [he, (D.tangent_normal s x _).mp ⟨w,rfl⟩, mul_zero, sub_zero, hB]
  have H := D.trace_restrict s x A' h₀ B h₁
  have hF : (D.metric.flat x.val).symm.toLinearMap.comp A' = F - L :=
    LinearMap.ext fun v => (D.metric.flat x.val).symm_apply_apply _
  rw [hF, map_sub, show LinearMap.trace ℝ _ L = A n n from LinearMap.trace_smulRight _ _] at H
  exact sub_eq_iff_eq_add.mp H

theorem laplace_split (x : level U u s) (f : M → ℝ) :
    letI := (D.embedded s).charted
    (∀ v w, Tensor.evaluate Fin.elim0 ![D.incl s x v, D.incl s x w] (D.hessian f x.val) =
      Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s f x) +
        D.theta x.val (D.incl s x v) (D.incl s x w) * normalAction g u f x.val) →
    D.laplace f x.val = D.leafLaplace s f x + D.mean x.val * normalAction g u f x.val +
      Tensor.evaluate Fin.elim0 ![normal g u x.val, normal g u x.val] (D.hessian f x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite I x.val
  letI := tangent_finite J x
  intro h
  let B := ((D.riemannian s).flat x).symm.toLinearMap.comp
    (Optical.bilinear (D.leafHessian s f x))
  let C := (D.hypersurface s).shape x
  let a := normalAction g u f x.val
  have hb (v w) : D.gamma s x (B v) w = Optical.bilinear (D.leafHessian s f x) v w :=
    (D.riemannian s).sharp_apply _ _
  have hc (v w) : D.gamma s x (C v) w = D.theta x.val (D.incl s x v) (D.incl s x w) := by
    have H := (D.hypersurface s).shape_lower x v w
    rw [D.form_eq] at H
    exact H
  have hh (v w) : Optical.bilinear (D.hessian f x.val) (D.incl s x v) (D.incl s x w) =
      D.gamma s x ((B + a • C) v) w := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, add_apply, smul_apply,
      hb, hc, smul_eq_mul, mul_comm a, Optical.bilinear_apply, Optical.bilinear_apply]
    exact h v w
  rw [laplace, leafLaplace, tensor_trace D.metric, tensor_trace (D.riemannian s),
    D.trace_split s x _ _ hh, map_add, map_smul, smul_eq_mul, mul_comm a, D.mean_eq,
    Optical.bilinear_apply]
  rfl

end Data
end Curvature.Initial.LocalLevels
