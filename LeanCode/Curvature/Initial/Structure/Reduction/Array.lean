import Curvature.Initial.RicciNorm.Array

/-!
# The pointwise bound after commuting the constraint trace

In Lemma 49.14 (`st:initial-angular:reductions`) the two curvature
terms act on different covariant slots. Work in a common orthonormal
basis. The entries of the unit normal are bounded by one and the
Riemann norm by twice the Ricci norm. Keep an absolute constant
independent of the level, the fields and the frame.
-/

open scoped Real
noncomputable section

namespace Curvature.Initial.Reduction
open DivCurl (arrayNorm arrayNorm_sq arrayNorm_nonneg blockNorm blockNorm_sq blockNorm_nonneg
  spatialNorm spatialNorm_sq spatialNorm_nonneg threeNorm threeNorm_sq threeNorm_nonneg)

private theorem term {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) :
    u i ^ 2 ≤ ∑ j, u j ^ 2 :=
  Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem one (a : Spatial → ℝ) (i : Spatial) : |a i| ≤ arrayNorm a := by
  apply le_of_sq_le_sq _ (arrayNorm_nonneg _)
  rw [sq_abs,arrayNorm_sq]
  exact term a i

theorem two (k : Block) (i l : Spatial) : |k i l| ≤ blockNorm k := by
  apply le_of_sq_le_sq _ (blockNorm_nonneg _)
  rw [sq_abs,blockNorm_sq]
  exact (term (k i) l).trans (Finset.single_le_sum
    (f := fun i => ∑ j, k i j ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

private theorem sum_bound {C : ℝ} {a : Spatial → ℝ} (h : ∀ i, |a i| ≤ C) :
    |∑ i, a i| ≤ 3 * C := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (f := fun i => |a i|) (g := fun _ => C) fun i _ => h i).trans_eq
    (by simp [Spatial])

theorem three (A : ThreeArray Spatial) (i j k : Spatial) :
    |A i j k| ≤ threeNorm A := by
  apply le_of_sq_le_sq _ (threeNorm_nonneg _)
  rw [sq_abs,threeNorm_sq]
  refine (term (A i j) k).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, A i j k ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ∑ k, A i j k ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem four {R : FourArray Spatial} (h : PairSkew R) (i a l j : Spatial) :
    |R i a l j| ≤ 2 * blockNorm (spatialRicci R) := by
  apply le_trans _ (RicciNorm.compare h).2
  apply le_of_sq_le_sq _ (spatialNorm_nonneg _)
  rw [sq_abs,spatialNorm_sq]
  refine (term (R i a l) j).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ a, ∑ l, ∑ j, R i a l j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ l, ∑ j, R i a l j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun l => ∑ j, R i a l j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)

def residual (k θ : Block) (α n : Spatial → ℝ) (A : ThreeArray Spatial)
    (R : FourArray Spatial) (j : Spatial) :=
  ∑ i, ∑ l, (k i l * A j i l + (θ i l + n i * α l) * A l i j -
    ∑ a, n a * (k l j * R i a l i + k i l * R i a l j))

variable (k θ : Block) (α n : Spatial → ℝ) (A : ThreeArray Spatial)
    {R : FourArray Spatial}

private theorem unit_mul (hn : arrayNorm n = 1) (i : Spatial) (x : ℝ) :
    |n i * x| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((one n i).trans_eq hn)

theorem entry (hn : arrayNorm n = 1) (h : PairSkew R) (j : Spatial) :
    |residual k θ α n A R j| ≤ 108 *
      ((blockNorm θ + arrayNorm α + blockNorm k) * threeNorm A +
      blockNorm k * blockNorm (spatialRicci R)) := by
  let B := blockNorm k * blockNorm (spatialRicci R)
  let C := (blockNorm θ + arrayNorm α + blockNorm k) * threeNorm A
  have hc : 0 ≤ C := mul_nonneg (add_nonneg
    (add_nonneg (blockNorm_nonneg _) (arrayNorm_nonneg _)) (blockNorm_nonneg _)) (threeNorm_nonneg _)
  have he (i l a : Spatial) :
      |n a * (k l j * R i a l i + k i l * R i a l j)| ≤ 4 * B := by
    refine (unit_mul n hn _ _).trans ((abs_add_le ..).trans ?_)
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (two k l j) (four h i a l i) (abs_nonneg _) (blockNorm_nonneg _))
      (mul_le_mul (two k i l) (four h i a l j) (abs_nonneg _) (blockNorm_nonneg _))).trans_eq ?_
    unfold B
    ring
  have ht (i l : Spatial) : |θ i l + n i * α l| ≤ blockNorm θ + arrayNorm α :=
    (abs_add_le ..).trans (add_le_add (two _ _ _) ((unit_mul n hn _ _).trans (one _ _)))
  refine le_trans (b := 3 * (3 * (C + 3 * (4 * B)))) ?_ ?_
  · refine sum_bound fun i => sum_bound fun l => (abs_sub ..).trans
      (add_le_add ((abs_add_le ..).trans ?_) (sum_bound (he i l)))
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (two k i l) (three A j i l) (abs_nonneg _) (blockNorm_nonneg _))
      (mul_le_mul (ht i l) (three A l i j) (abs_nonneg _)
        (add_nonneg (blockNorm_nonneg _) (arrayNorm_nonneg _)))).trans_eq ?_
    unfold C
    ring
  · change _ ≤ 108 * (C + B)
    linarith only [hc]

theorem estimate (hn : arrayNorm n = 1) (h : PairSkew R) :
    arrayNorm (residual k θ α n A R) ≤ 324 *
      ((blockNorm θ + arrayNorm α + blockNorm k) * threeNorm A +
        blockNorm k * blockNorm (spatialRicci R)) := by
  let C := (blockNorm θ + arrayNorm α + blockNorm k) * threeNorm A +
    blockNorm k * blockNorm (spatialRicci R)
  have he : arrayNorm (residual k θ α n A R) ≤ ∑ j, |residual k θ α n A R j| := by
    apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [arrayNorm_sq]
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun j => |residual k θ α n A R j|) (fun _ _ => abs_nonneg _)
  refine he.trans ((Finset.sum_le_sum (g := fun _ => 108*C) fun j _ =>
    entry k θ α n A hn h j).trans_eq ?_)
  change (∑ _ : Spatial, 108*C) = 324*C
  simp [Spatial]
  ring

end Curvature.Initial.Reduction
