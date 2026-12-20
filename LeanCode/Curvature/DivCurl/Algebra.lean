import Curvature.DivCurl.Components

/-!
# Curvature contribution to the div–curl current

The pointwise calculation of `lem:divcurl:spacetime`. The two quartic
contractions cancel by symmetry of the second form. The observer norm
decomposition then gives the coefficient `5/8` with both normal blocks
retained throughout the calculation.
-/

noncomputable section

namespace Curvature.DivCurl

/-- Components of the current in a spatial orthonormal frame. -/
def current (k : Block) (D : ThreeArray Spatial) (i : Spatial) : ℝ :=
  ∑ j, ∑ l, k j l * D j i l

/-- The intrinsic curvature contribution with the input and output slots
in the order of the commutator formula. -/
def curvatureTerm (Ric k : Block) (S : FourArray Spatial) : ℝ :=
  (∑ j, ∑ p, ∑ l, Ric j p * k j l * k p l) -
    ∑ i, ∑ j, ∑ p, ∑ l, S i j p l * k j l * k i p

def spatialPair (S T : FourArray Spatial) : ℝ :=
  ∑ i, ∑ j, ∑ p, ∑ l, S i j p l * T i j p l

def productBlock (k : Block) : FourArray Spatial :=
  fun i j p l ↦ k i p * k j l

def crossedBlock (k : Block) : FourArray Spatial :=
  fun i j p l ↦ k i l * k j p

theorem pair_abs_le (k h : Block) : |pair k h| ≤ blockNorm k * blockNorm h := by
  apply le_of_sq_le_sq _ (mul_nonneg (blockNorm_nonneg _) (blockNorm_nonneg _))
  rw [sq_abs, mul_pow, blockNorm_sq, blockNorm_sq]
  simpa only [pair, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Spatial × Spatial ↦ k a.1 a.2)
      (fun a ↦ h a.1 a.2)

theorem spatialPair_abs_le (S T : FourArray Spatial) :
    |spatialPair S T| ≤ spatialNorm S * spatialNorm T := by
  apply le_of_sq_le_sq _ (mul_nonneg (spatialNorm_nonneg _) (spatialNorm_nonneg _))
  rw [sq_abs, mul_pow, spatialNorm_sq, spatialNorm_sq]
  simpa only [spatialPair, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Spatial × Spatial × Spatial × Spatial ↦ S a.1 a.2.1 a.2.2.1 a.2.2.2)
      (fun a ↦ T a.1 a.2.1 a.2.2.1 a.2.2.2)

theorem current_bound (k : Block) (D : ThreeArray Spatial) :
    arrayNorm (current k D) ≤ blockNorm k * threeNorm D := by
  apply le_of_sq_le_sq _ (mul_nonneg (blockNorm_nonneg _) (threeNorm_nonneg _))
  rw [arrayNorm_sq, mul_pow, blockNorm_sq, threeNorm_sq]
  calc
    _ ≤ ∑ i, (∑ j, ∑ l, k j l ^ 2) * (∑ j, ∑ l, D j i l ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [current, Fintype.sum_prod_type] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : Spatial × Spatial ↦ k a.1 a.2)
          (fun a ↦ D a.1 i a.2)
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (_ * ·) Finset.sum_comm

theorem spatialPair_product (k : Block) :
    spatialPair (productBlock k) (productBlock k) = blockNorm k ^ 4 := by
  have he : blockNorm k ^ 4 = blockNorm k ^ 2 * blockNorm k ^ 2 := by ring
  rw [he, blockNorm_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [productBlock]; ring

theorem productBlock_norm (k : Block) : spatialNorm (productBlock k) = blockNorm k ^ 2 := by
  have he : spatialNorm (productBlock k) ^ 2 = blockNorm k ^ 4 := by
    rw [spatialNorm_sq, ← spatialPair_product, spatialPair]
    simp only [sq]
  exact (sq_eq_sq₀ (spatialNorm_nonneg _) (sq_nonneg _)).mp (by rw [he]; ring)

/-- Both contracted pairs give the same coefficient of the square of k. -/
theorem spatialPair_crossed (k : Block) (hk : k.IsSymm) :
    spatialPair (crossedBlock k) (productBlock k) = pair (square k) (square k) := by
  unfold spatialPair pair
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [square_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [crossedBlock, productBlock]
  rw [hk.apply j p, hk.apply j l]
  ring

theorem curvatureTerm_eq (Ric k : Block) (S : FourArray Spatial) (hk : k.IsSymm) :
    curvatureTerm Ric k S = pair Ric (square k) - spatialPair S (productBlock k) := by
  unfold curvatureTerm pair spatialPair
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [square_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hk.apply p l, mul_assoc]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [productBlock]
    ring

/-- The two curvature actions on the covariant slots of the second form.
The third curvature slot is the index of the output component. -/
def commutatorTerm (S : FourArray Spatial) (k : Block) : ℝ :=
  ∑ i, ∑ j, ∑ l, k j l *
    (-(∑ p, S i j p l * k i p) - ∑ p, S i j p i * k p l)

/-- Skewness in the last pair produces the positive Ricci contraction. -/
theorem commutator_eq_curvatureTerm (S : FourArray Spatial) (hS : PairSkew S) (k : Block) :
    commutatorTerm S k = curvatureTerm (spatialRicci S) k S := by
  have ht (i j l : Spatial) :
      k j l * (-(∑ p, S i j p l * k i p) - ∑ p, S i j p i * k p l) =
        (∑ p, S i j i p * k j l * k p l) -
        ∑ p, S i j p l * k j l * k i p := by
    rw [mul_sub, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hS.second i j p i]
    ring
  unfold commutatorTerm curvatureTerm
  simp only [ht, Finset.sum_sub_distrib, spatialRicci, Matrix.of_apply, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The exchange of the first two slots measures exactly the square of
the alternating part. This also covers zero and diagonal components. -/
theorem derivative_exchange (D : ThreeArray Spatial) :
    (∑ i, ∑ j, ∑ l, D i j l * D j i l) =
      threeNorm D ^ 2 - 1 / 2 * threeNorm (codazzi D) ^ 2 := by
  have he : (∑ i, ∑ j, ∑ l, D j i l ^ 2) = ∑ i, ∑ j, ∑ l, D i j l ^ 2 :=
    Finset.sum_comm
  have h (u v : ℝ) : (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * (u * v) := by ring
  rw [threeNorm_sq, threeNorm_sq]
  simp only [codazzi, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he]
  ring

namespace ComponentEquations

variable {R : Components} {S : FourArray Spatial} {Ric k : Block}
    {D : ThreeArray Spatial} {scal : ℝ} (h : ComponentEquations R S Ric k D scal)

include h

theorem spatial_pair_gauss :
    spatialPair (spatialBlock R) (productBlock k) = spatialPair S (productBlock k) +
      spatialPair (productBlock k) (productBlock k) -
      spatialPair (crossedBlock k) (productBlock k) := by
  simp only [spatialPair, spatialBlock, h.gauss, productBlock, crossedBlock, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The pairings coming from the two copies of `k²` cancel exactly. -/
theorem curvature_cancellation (hk : k.IsSymm) :
    curvatureTerm Ric k S =
      pair (Ric - square k) (square k) - spatialPair (spatialBlock R) (productBlock k) +
        blockNorm k ^ 4 := by
  have hp : pair (Ric - square k) (square k) =
      pair Ric (square k) - pair (square k) (square k) := by
    simp only [pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [curvatureTerm_eq _ _ _ hk, h.spatial_pair_gauss, spatialPair_crossed k hk,
    spatialPair_product, hp]
  ring

/-- Pointwise lower bound with the exact `5/8` gain from the two weighted
normal blocks. No division by a component norm is used. -/
theorem lower_bound (hk : k.IsSymm) :
    (1 / 2 : ℝ) * blockNorm k ^ 4 - 5 / 8 * spacetimeNorm R ^ 2 ≤
      curvatureTerm Ric k S - 1 / 2 * threeNorm (codazzi D) ^ 2 := by
  let e := blockNorm (Ric - square k)
  let a := spatialNorm (spatialBlock R)
  let c := threeNorm (codazzi D)
  let t := blockNorm k ^ 2
  have he : -e * t ≤ pair (Ric - square k) (square k) := by
    rw [neg_mul]
    apply (abs_le.mp ?_).1
    exact (pair_abs_le _ _).trans (mul_le_mul_of_nonneg_left (blockNorm_square k)
      (blockNorm_nonneg _))
  have ha : spatialPair (spatialBlock R) (productBlock k) ≤ a * t := by
    have H := (abs_le.mp (spatialPair_abs_le (spatialBlock R) (productBlock k))).2
    rw [productBlock_norm] at H
    exact H
  have hnorm : spacetimeNorm R ^ 2 = 4 * e ^ 2 + 4 * c ^ 2 + a ^ 2 := h.norm_sq
  rw [h.curvature_cancellation hk, hnorm, show blockNorm k ^ 4 = t ^ 2 by dsimp [t]; ring]
  change 1 / 2 * t ^ 2 - 5 / 8 * (4 * e ^ 2 + 4 * c ^ 2 + a ^ 2) ≤
    pair (Ric - square k) (square k) - spatialPair (spatialBlock R) (productBlock k) +
      t ^ 2 - 1 / 2 * c ^ 2
  nlinarith only [he, ha, sq_nonneg (t - (e + a)), sq_nonneg (2 * e - a / 2), sq_nonneg c]

/-- Combined lower estimate in precisely the form obtained by contracting
the commutation identity in an orthonormal frame. -/
theorem current_divergence_lower (hk : k.IsSymm) (hS : PairSkew S)
    (hRic : Ric = spatialRicci S) :
    threeNorm D ^ 2 + 1 / 2 * blockNorm k ^ 4 - 5 / 8 * spacetimeNorm R ^ 2 ≤
      (∑ i, ∑ j, ∑ l, D i j l * D j i l) + commutatorTerm S k := by
  rw [derivative_exchange, commutator_eq_curvatureTerm S hS, ← hRic]
  linarith only [h.lower_bound hk]

end ComponentEquations
end Curvature.DivCurl
