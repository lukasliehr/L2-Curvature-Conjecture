import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Ordered square sums for the moving current

The input and output fibre ranks may differ. The length of a linear map is
its Hilbert-Schmidt norm in an orthonormal basis of the source.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Current

variable {ι κ V W : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def length {A : Type*} [Norm A] (a : ι → A) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)

def pairLength {A : Type*} [Norm A] (a : ι → κ → A) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖a i j‖ ^ 2)

def mapLength (b : OrthonormalBasis ι ℝ V) (L : V →ₗ[ℝ] W) : ℝ :=
  length (fun i => L (b i))

def curvatureLength (b : OrthonormalBasis κ ℝ V) (R : ι → ι → V →ₗ[ℝ] V) : ℝ :=
  pairLength (fun i j => mapLength b (R i j))

variable {A : Type*} [Norm A]

theorem length_sq (a : ι → A) : length a ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pairLength_sq (a : ι → κ → A) : pairLength a ^ 2 = ∑ i, ∑ j, ‖a i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem length_nonneg (a : ι → A) : 0 ≤ length a := Real.sqrt_nonneg _
theorem pairLength_nonneg (a : ι → κ → A) : 0 ≤ pairLength a := Real.sqrt_nonneg _

theorem norm_le_length (a : ι → A) (i : ι) : ‖a i‖ ≤ length a := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem length_le_pairLength (a : ι → κ → A) (i : ι) : length (a i) ≤ pairLength a := by
  apply Real.le_sqrt_of_sq_le
  rw [length_sq]
  exact Finset.single_le_sum (f := fun j => ∑ k, ‖a j k‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem norm_le_pairLength (a : ι → κ → A) (i : ι) (j : κ) : ‖a i j‖ ≤ pairLength a :=
  (norm_le_length _ j).trans (length_le_pairLength a i)

theorem mapLength_nonneg (b : OrthonormalBasis ι ℝ V) (L : V →ₗ[ℝ] W) :
    0 ≤ mapLength b L := length_nonneg _

theorem curvatureLength_nonneg (b : OrthonormalBasis κ ℝ V) (R : ι → ι → V →ₗ[ℝ] V) :
    0 ≤ curvatureLength b R := pairLength_nonneg _

theorem norm_apply_le (b : OrthonormalBasis ι ℝ V) (L : V →ₗ[ℝ] W) (x : V) :
    ‖L x‖ ≤ mapLength b L * ‖x‖ := by
  calc
    ‖L x‖ = ‖∑ i, ⟪b i, x⟫ • L (b i)‖ := by
      simpa only [map_sum, map_smul] using congrArg (fun v => ‖L v‖) (b.sum_repr' x).symm
    _ ≤ ∑ i, ‖L (b i)‖ * ‖⟪b i, x⟫‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_smul, mul_comm])
    _ ≤ _ := by
      have H := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i => ‖L (b i)‖) (fun i => ‖⟪b i, x⟫‖)
      rw [b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _)] at H
      exact H

theorem norm_curvature_apply_le (b : OrthonormalBasis κ ℝ V)
    (R : ι → ι → V →ₗ[ℝ] V) (i j : ι) (v : V) :
    ‖R i j v‖ ≤ curvatureLength b R * ‖v‖ := by
  apply (norm_apply_le b (R i j) v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H := norm_le_pairLength (fun i j => mapLength b (R i j)) i j
  rwa [Real.norm_of_nonneg (mapLength_nonneg _ _)] at H

/-- The diagonal trace and antisymmetric array of first derivatives. -/
def tracePart (P : ι → ι → W) : W := ∑ i, P i i

def alternating (P : ι → ι → W) (i j : ι) : W := P i j - P j i

theorem crossed (P : ι → ι → W) :
    ∑ i, ∑ j, ⟪P i j, P j i⟫ =
      pairLength P ^ 2 - 1 / 2 * pairLength (alternating P) ^ 2 := by
  have H : ∑ i, ∑ j, ‖P j i‖ ^ 2 = ∑ i, ∑ j, ‖P i j‖ ^ 2 := Finset.sum_comm
  rw [pairLength_sq, pairLength_sq]
  simp only [alternating, norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [H]
  ring

theorem trace_sq (P : ι → ι → W) :
    ∑ i, ∑ j, ⟪P i i, P j j⟫ = ‖tracePart P‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, tracePart, sum_inner]
  simp only [inner_sum]

end Curvature.Current
