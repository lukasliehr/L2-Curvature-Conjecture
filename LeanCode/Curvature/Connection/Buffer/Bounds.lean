import Curvature.Connection.Buffer.Multiplier
import Curvature.Elliptic.GradientEstimates.Count

/-!
# Quantitative product estimates in the two sum norms

Lemma 39.7. The bilinear operator norm suffices as the fibre bound.
The multiplier and the bounded-field product use the same sum of
binomial coefficients, including the term of order zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Connection.Buffer

open Weighted (X Index JetIndex degree)
open Mixed (subindices binomial)
open Elliptic.GradientEstimates (total_binomial)
open Einstein.Iteration (boundedClass boundedClass_ae productL2)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ}

def productFactor (r : ℕ) := ∑ α : JetIndex r, (2:ℝ) ^ degree α.val

private theorem slot_bound (R : JetIndex r → E →L[ℝ] F) (hr : ∀ α x, ‖R α x‖ ≤ ‖x‖)
    (β : Index) (x : E) : ‖slot R β x‖ ≤ ‖x‖ := by
  unfold slot
  split
  · exact hr _ _
  · simp

set_option maxHeartbeats 550000 in
private theorem estimate {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : (X →ᵇ E) →L[ℝ] V →L[ℝ] G) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ f g, ‖B f g‖ ≤ c * ‖f‖ * ‖g‖)
    (R : JetIndex r → U →L[ℝ] V) (hr : ∀ α x, ‖R α x‖ ≤ ‖x‖)
    (u : Cb r E) (v : U) :
    (∑ α, ‖expansion B R α u v‖) ≤ productFactor r * (c * ‖u‖ * ‖v‖) := by
  rw [productFactor,Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [expansion_apply,← total_binomial,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((hb _ _).trans ?_) (Nat.cast_nonneg _)
  have he (α : JetIndex r) (u : Cb r E) : ‖Cb.read α u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val α
  exact mul_le_mul (mul_le_mul_of_nonneg_left (slot_bound (Cb.read (r := r) (E := E)) he β u) hc)
    (slot_bound R hr (α.val-β) v) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))

namespace Cb

theorem multiply_bound (B : E →L[ℝ] F →L[ℝ] G) (u : Cb r E) (v : Cb r F) :
    ‖multiply r B u v‖ ≤ productFactor r * (‖B‖ * ‖u‖ * ‖v‖) := by
  rw [norm_eq]
  refine estimate (productBC B) (norm_nonneg B) ?_ read
    (fun α x => PiLp.norm_apply_le x.val α) u v
  intro f g
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  exact (B.le_opNorm₂ (f x) (g x)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg B))
    (g.norm_coe_le_norm x) (norm_nonneg _) (by positivity))

end Cb

private theorem boundedClass_bound (u : X →ᵇ E) : ‖boundedClass u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg u)
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [boundedClass_ae u] with x hx
  rw [hx]
  exact u.norm_coe_le_norm x

namespace H

theorem multiply_bound {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (B : E →L[ℝ] W →L[ℝ] Z) (u : Cb r E) (v : H r W) :
    ‖multiply r B u v‖ ≤ productFactor r * (‖B‖ * ‖u‖ * ‖v‖) := by
  rw [norm_eq]
  refine estimate (productL2 B) (norm_nonneg B) ?_ read
    (fun α x => PiLp.norm_apply_le x.val α) u v
  intro f g
  exact (B.norm_holder_apply_apply_le (r := 2) (boundedClass f) g).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (boundedClass_bound f) (norm_nonneg B)) (norm_nonneg g))

end H
end Curvature.Connection.Buffer
