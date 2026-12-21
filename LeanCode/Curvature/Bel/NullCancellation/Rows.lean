import Curvature.Bel.NullFlux
import Curvature.Bel.Causal.Flux

/-!
# The transverse rows in an adapted null frame

Lemma 19.15 (`sc:bel:null-cancellation`), Steps 2–3. Subtract the
rotated first row from the second. Its squared length plus that of
the final row is precisely the outgoing flux.
-/

noncomputable section

namespace Curvature.Bel.NullCancellation

variable {ι : Type*} [Fintype ι]

private theorem nonneg (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem schwarz (u v : ι → ℝ) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private theorem rows_bound (z : Spatial → ι → ℝ) (w : ι → ℝ)
    (hw : w ⬝ᵥ w = z 0 ⬝ᵥ z 0) (ho : z 0 ⬝ᵥ w = 0)
    (U f : ℝ) (hU : U = z 0 ⬝ᵥ z 0 + z 1 ⬝ᵥ z 1 + z 2 ⬝ᵥ z 2)
    (hf : f = U - 2 * (z 1 ⬝ᵥ w))
    (P : Spatial → Spatial → ℝ) (hP : ∀ i j, P i j = delta i j * U - 2 * (z i ⬝ᵥ z j)) :
    (∑ i, P 0 i^2) + (∑ i, P 1 i^2) ≤ 12 * U * f := by
  let e := z 1 - w
  have hc : f = e ⬝ᵥ e + z 2 ⬝ᵥ z 2 := by
    rw [hf,hU]
    simp only [e,sub_dotProduct,dotProduct_sub,hw,dotProduct_comm w (z 1)]
    ring
  have he : z 0 ⬝ᵥ e = z 0 ⬝ᵥ z 1 := by rw [dotProduct_sub,ho,sub_zero]
  have hd : (z 1 ⬝ᵥ z 1 - z 0 ⬝ᵥ z 0)^2 ≤
      (2 * (z 0 ⬝ᵥ z 0 + z 1 ⬝ᵥ z 1)) * (e ⬝ᵥ e) := by
    have hu : (z 1 + w) ⬝ᵥ e = z 1 ⬝ᵥ z 1 - z 0 ⬝ᵥ z 0 := by
      simp only [e,add_dotProduct,dotProduct_sub,hw,dotProduct_comm w (z 1)]
      ring
    have hv : (z 1 + w) ⬝ᵥ (z 1 + w) ≤ 2 * (z 0 ⬝ᵥ z 0 + z 1 ⬝ᵥ z 1) := by
      have hh := nonneg (z 1 - w)
      simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,hw] at hh ⊢
      linarith only [hh]
    rw [← hu]
    exact (schwarz _ _).trans (mul_le_mul_of_nonneg_right hv (nonneg e))
  have hs : (∑ i, P 0 i^2) + (∑ i, P 1 i^2) =
      2 * (z 1 ⬝ᵥ z 1 - z 0 ⬝ᵥ z 0)^2 + 2 * (z 2 ⬝ᵥ z 2)^2 +
      8 * (z 0 ⬝ᵥ e)^2 + 4 * (z 0 ⬝ᵥ z 2)^2 + 4 * (z 1 ⬝ᵥ z 2)^2 := by
    simp +decide [Fin.sum_univ_three,hP,delta,hU,dotProduct_comm (z 1) (z 0),he]
    ring
  rw [hs,hc,hU]
  linarith only [hd,schwarz (z 0) e,schwarz (z 0) (z 2),schwarz (z 1) (z 2),
    mul_nonneg (nonneg (z 1)) (nonneg e),mul_nonneg (nonneg (z 2)) (nonneg e),
    mul_nonneg (nonneg (z 0)) (nonneg (z 2)),mul_nonneg (nonneg (z 1)) (nonneg (z 2)),
    sq_nonneg (z 2 ⬝ᵥ z 2)]

private def rows (A D : Block) (i : Spatial) : Spatial ⊕ Spatial → ℝ :=
  Sum.elim (A i) (D i)

theorem pressure_bound {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (P : Spatial → Spatial → ℝ)
    (hp : ∀ i j, P i j = delta i j * energy A D - 2 * stress A D i j) :
    (∑ i, P 0 i^2) + (∑ i, P 1 i^2) ≤ 12 * energy A D * (energy A D + flux A D 2) := by
  refine rows_bound (rows A D) (rows D (-A) 0) ?_ ?_ _ _ ?_ ?_ _ ?_
  · simp only [rows,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Matrix.neg_apply,neg_mul_neg,add_comm]
  · simp only [rows,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,mul_comm,add_neg_cancel]
  · simp only [rows,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      energy,WeylArray.blockLengthSq,sq]
    rw [Fin.sum_univ_three (fun i => ∑ j, A i j * A i j),
      Fin.sum_univ_three (fun i => ∑ j, D i j * D i j)]
    ring
  · rw [Null.flux_three]
    simp only [rows,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
      mul_comm (A 0 _) (D 1 _)]
    ring
  · intro i j
    rw [hp]
    simp only [stress,Matrix.add_apply,Matrix.mul_apply,rows,dotProduct,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,ha.apply j,hd.apply j]

end Curvature.Bel.NullCancellation
