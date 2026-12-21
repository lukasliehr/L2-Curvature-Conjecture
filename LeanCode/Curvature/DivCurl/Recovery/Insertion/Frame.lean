import Curvature.DivCurl.Recovery.Insertion.Arrays

/-!
# Components of the derivative in one adapted frame

For `st:a21-intrinsic-recovery:bounds`, each tuple of adapted frame
indices selects a component of a spatial restriction. This applies
both to the new derivative and to every corrected tuple.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Tensor.WeightedContractions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

local notation "I" => 𝓘(ℝ,E)

theorem W_component_le (a : ℕ) {p : M} (e : Frame h.spatial p) (w : Fin (4+a) → Slot) :
    letI := tangent_finite J (j p)
    |Tensor.covariantEquiv _ _ (h.W a p)
      (Fin.cons (α := fun _ => TangentSpace J (j p)) (T p)
        (fun i => mfderiv I J j p (e.val i)) ∘ w)| ≤ h.u a p := by
  letI := tangent_finite J (j p)
  rw [← h.restricted_component a e.val w]
  exact h.U_component_le a _ e _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

theorem U_deriv_component_le (a : ℕ) (τ : Finset (Fin (4+a))) {p : M} (e : Frame h.spatial p)
    (v : Fin (4+a-τ.card+1) → Spatial) :
    |Tensor.components e.val 0 _ (Tensor.covariantDerivative b h.spatial.toSmoothMetric
      (h.U a τ) p) (Fin.elim0,v)| ≤
        h.u (a+1) p + (4+(a:ℝ)) * (3 * (h.kLength p * h.u a p)) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  have he : e.val ∘ v = Fin.cons (e.val (v 0)) (e.val ∘ Fin.tail v) := by
    rw [← Fin.comp_cons,Fin.cons_self_tail]
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,he,h.U_deriv_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [slot_arguments]
    have hn := h.W_component_le (a+1) e
      (Fin.cons (α := fun _ => Slot) (v 0).succ (slotEmbedding τ (Fin.tail v)))
    rw [Fin.comp_cons,Fin.cons_succ] at hn
    exact hn
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb := Insertion.correction_bound τ (T p) (mfderiv I J j p).toLinearMap
      e.val (Fin.tail v) (Tensor.covariantEquiv _ _ (h.W a p))
      (h.k p (e.val (v 0))) (h.kSharp p (e.val (v 0))) (h.W_component_le a e)
      (h.k_component_le e (v 0)) (h.kSharp_coord p e (e.val (v 0)))
    exact (Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp)

end Curvature.DivCurl.MaximalVacuum
