import Curvature.DivCurl.Recovery.Insertion.Frame

/-!
# First derivative bound for all restrictions of a jet

Step 1 of `st:a21-intrinsic-recovery:bounds`. Count the ordered spatial
components at rank at most `4+a+1` and the choices of normal positions.
The resulting coefficient depends only on the jet order.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

def insertionCost (a : ℕ) : ℝ :=
  2^(4+a) * (3^(4+a+1) * (1 + (4+(a:ℝ)) * 3))

theorem insertionCost_nonneg (a : ℕ) : 0 ≤ insertionCost a := by
  unfold insertionCost
  positivity

theorem insertionCost_mono : Monotone insertionCost := by
  intro a m ham
  unfold insertionCost
  gcongr <;> norm_num

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

theorem U_deriv_le (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    h.spatial.tensorNorm (Tensor.covariantDerivative b h.spatial.toSmoothMetric (h.U a τ) p) ≤
      3^(4+a+1) * (1 + (4+(a:ℝ)) * 3) * (h.u (a+1) p + h.kLength p * h.u a p) := by
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  let B := Tensor.covariantDerivative b h.spatial.toSmoothMetric (h.U a τ)
  rw [tensorNorm_components h.spatial e B,mul_assoc]
  have hb (i : Tensor.Index Spatial 0 (4+a-τ.card+1)) :
      |Tensor.components e.val 0 _ (B p) i| ≤
        h.u (a+1) p + (4+(a:ℝ)) * (3 * (h.kLength p * h.u a p)) := by
    obtain ⟨i,v⟩ := i
    rw [show i = Fin.elim0 from Subsingleton.elim _ _]
    exact h.U_deriv_component_le b a τ e v
  refine (Insertion.norm_le hb).trans ?_
  have hw := h.u_nonneg (a+1) p
  have hz := mul_nonneg (h.kLength_nonneg p) (h.u_nonneg a p)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simp only [Tensor.Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Spatial,
      pow_zero,one_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [← mul_assoc,add_mul 1,one_mul]
    exact add_le_add (le_add_of_nonneg_right hz)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (by positivity))

theorem sum_U_deriv_le (a : ℕ) (p : M) :
    ∑ τ, h.spatial.tensorNorm (Tensor.covariantDerivative b h.spatial.toSmoothMetric (h.U a τ) p)
      ≤ insertionCost a * (h.u (a+1) p + h.kLength p * h.u a p) := by
  exact (Finset.sum_le_sum (fun τ _ => h.U_deriv_le b a τ p)).trans_eq (by
    simp [insertionCost,mul_assoc])

end Curvature.DivCurl.MaximalVacuum
