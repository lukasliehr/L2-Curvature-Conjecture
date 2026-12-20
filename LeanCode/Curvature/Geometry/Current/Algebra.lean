import Curvature.Geometry.Current.Lengths

/-!
# The current in an orthonormal frame

Part 11, `st:ordinary:current`. The two orders of the second derivative are
subtracted after interchanging the trace indices. The four moving-frame terms
are kept separate so the exact remainder is available when the isometry is parallel.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Current

variable {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def first (b : OrthonormalBasis ι ℝ V) (L : ι → V →ₗ[ℝ] W) (i j : ι) : W := L i (b j)

/-- Ordered sums agree with the Hilbert-Schmidt norm of the derivative in each base direction. -/
theorem first_sq (b : OrthonormalBasis ι ℝ V) (L : ι → V →ₗ[ℝ] W) :
    pairLength (first b L) ^ 2 = ∑ i, mapLength b (L i) ^ 2 := by
  simp only [pairLength_sq, mapLength, length_sq, first]

def principal (P : ι → ι → W) : ℝ :=
  pairLength P ^ 2 - 1 / 2 * pairLength (alternating P) ^ 2 - ‖tracePart P‖ ^ 2

def curvatureTerm (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] W)
    (R : ι → ι → V →ₗ[ℝ] V) (S : ι → ι → W →ₗ[ℝ] W) (i j : ι) : ℝ :=
  ⟪F (b j), S i j (F (b i)) - F (R i j (b i))⟫

def movingTerm (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] W) (L : ι → V →ₗ[ℝ] W)
    (Q : ι → ι → V) (i j : ι) : ℝ :=
  ⟪F (Q i j), first b L j i⟫ + ⟪F (b j), L j (Q i i)⟫ -
  ⟪F (Q i i), first b L j j⟫ - ⟪F (b i), L j (Q i j)⟫

def differentiatedTerm (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] W) (L : ι → V →ₗ[ℝ] W)
    (Q : ι → ι → V) (H : ι → ι → ι → W) (i j : ι) : ℝ :=
  ⟪first b L i j + F (Q i j), first b L j i⟫ + ⟪F (b j), H i j i + L j (Q i i)⟫ -
  (⟪first b L i i + F (Q i i), first b L j j⟫ + ⟪F (b i), H i j j + L j (Q i j)⟫)

theorem divergence_identity (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] W)
    (L : ι → V →ₗ[ℝ] W) (Q : ι → ι → V) (H : ι → ι → ι → W)
    (R : ι → ι → V →ₗ[ℝ] V) (S : ι → ι → W →ₗ[ℝ] W)
    (hH : ∀ i j k, H i j k - H j i k = S i j (F (b k)) - F (R i j (b k))) :
    (∑ i, ∑ j, differentiatedTerm b F L Q H i j) - principal (first b L) =
      ∑ i, ∑ j, (curvatureTerm b F R S i j + movingTerm b F L Q i j) := by
  have he (i j : ι) : differentiatedTerm b F L Q H i j =
      (⟪first b L i j, first b L j i⟫ - ⟪first b L i i, first b L j j⟫) +
      (⟪F (b j), H i j i⟫ - ⟪F (b i), H i j j⟫) + movingTerm b F L Q i j := by
    simp only [differentiatedTerm, movingTerm, inner_add_left, inner_add_right]
    ring
  have hc : ∑ i, ∑ j, curvatureTerm b F R S i j =
      ∑ i, ∑ j, (⟪F (b j), H i j i⟫ - ⟪F (b i), H i j j⟫) := by
    simp only [curvatureTerm, ← hH, inner_sub_right, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => ⟪F (b j), H j i i⟫)]
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [crossed, trace_sq]
  simp only [Finset.sum_sub_distrib] at hc
  rw [hc, principal]
  ring

theorem curvatureTerm_bound (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ W)
    (F : V →ₗ[ℝ] W) (R : ι → ι → V →ₗ[ℝ] V) (S : ι → ι → W →ₗ[ℝ] W)
    (i j : ι) :
    |curvatureTerm b F R S i j| ≤
      (curvatureLength b R + curvatureLength c S) * mapLength b F ^ 2 := by
  have hf (k : ι) : ‖F (b k)‖ ≤ mapLength b F := norm_le_length (fun a => F (b a)) k
  have hF := mapLength_nonneg b F
  have hS := curvatureLength_nonneg c S
  have hR := curvatureLength_nonneg b R
  have hRi := norm_curvature_apply_le b R i j (b i)
  rw [b.norm_eq_one, mul_one] at hRi
  calc
    _ ≤ ‖F (b j)‖ * ‖S i j (F (b i)) - F (R i j (b i))‖ := abs_real_inner_le_norm _ _
    _ ≤ mapLength b F * (‖S i j (F (b i))‖ + ‖F (R i j (b i))‖) :=
      mul_le_mul (hf _) (norm_sub_le _ _) (norm_nonneg _) hF
    _ ≤ mapLength b F * (curvatureLength c S * mapLength b F +
        mapLength b F * curvatureLength b R) := by
      apply mul_le_mul_of_nonneg_left _ hF
      exact add_le_add
        ((norm_curvature_apply_le c S i j _).trans (mul_le_mul_of_nonneg_left (hf _) hS))
        ((norm_apply_le b F _).trans (mul_le_mul_of_nonneg_left hRi hF))
    _ = _ := by ring

theorem movingTerm_bound (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] W)
    (L : ι → V →ₗ[ℝ] W) (Q : ι → ι → V) (i j : ι) :
    |movingTerm b F L Q i j| ≤ 4 * (pairLength Q * mapLength b F * pairLength (first b L)) := by
  have hf := mapLength_nonneg b F
  have hp := pairLength_nonneg (first b L)
  have hi (a d e k : ι) :
      |⟪F (Q a d), first b L e k⟫| ≤ pairLength Q * mapLength b F * pairLength (first b L) := by
    rw [mul_comm (pairLength Q)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((norm_apply_le b F _).trans (mul_le_mul_of_nonneg_left (norm_le_pairLength Q a d) hf))
      (norm_le_pairLength _ e k) (norm_nonneg _) (mul_nonneg hf (pairLength_nonneg _)))
  have hj (a d e k : ι) :
      |⟪F (b a), L d (Q e k)⟫| ≤ pairLength Q * mapLength b F * pairLength (first b L) := by
    have hl : mapLength b (L d) ≤ pairLength (first b L) := length_le_pairLength (first b L) d
    calc
      _ ≤ ‖F (b a)‖ * ‖L d (Q e k)‖ := abs_real_inner_le_norm _ _
      _ ≤ mapLength b F * (pairLength (first b L) * pairLength Q) :=
        mul_le_mul (norm_le_length (fun l => F (b l)) a)
          ((norm_apply_le b (L d) _).trans
            (mul_le_mul hl (norm_le_pairLength Q e k) (norm_nonneg _) hp)) (norm_nonneg _) hf
      _ = _ := by ring
  unfold movingTerm
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  have h := abs_add_le ⟪F (Q i j), first b L j i⟫ ⟪F (b j), L j (Q i i)⟫
  linarith only [h, hi i j j i, hj j j i i, hi i i j j, hj i j i j]

/-- The constant only depends on the base dimension, even for an arbitrary
target fibre rank. -/
theorem divergence_estimate (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ W)
    (F : V →ₗ[ℝ] W) (L : ι → V →ₗ[ℝ] W) (Q : ι → ι → V)
    (R : ι → ι → V →ₗ[ℝ] V) (S : ι → ι → W →ₗ[ℝ] W) :
    |∑ i, ∑ j, (curvatureTerm b F R S i j + movingTerm b F L Q i j)| ≤
      4 * (Fintype.card ι : ℝ) ^ 2 *
        ((curvatureLength b R + curvatureLength c S) * mapLength b F ^ 2 +
          pairLength Q * mapLength b F * pairLength (first b L)) := by
  let A := (curvatureLength b R + curvatureLength c S) * mapLength b F ^ 2
  let B := pairLength Q * mapLength b F * pairLength (first b L)
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (curvatureLength_nonneg _ _) (curvatureLength_nonneg _ _)) (sq_nonneg _)
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, 4 * (A + B) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))
      apply (abs_add_le _ _).trans
      apply (add_le_add (curvatureTerm_bound b c F R S i j) (movingTerm_bound b F L Q i j)).trans
      change A + 4 * B ≤ _
      linarith
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, B]
      ring

end Curvature.Current
