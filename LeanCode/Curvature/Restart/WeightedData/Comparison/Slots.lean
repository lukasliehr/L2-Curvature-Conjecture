import Curvature.Restart.WeightedData.Comparison.Matrix
import Curvature.Restart.WeightedData.Basic

/-!
# Sharp energy comparisons in each labelled block

The derivative label is summed with the Euclidean metric. For H
the three metric slots occur in tensor order (i,j,r), and the
storage order is (r,i,j). Both square sums include every entry.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Kronecker
noncomputable section

namespace Curvature.Restart.Exterior

variable {R Λ : ℝ} {g : X → Mat} {x : X}

private theorem rotate (f : Idx → Idx → Idx → ℝ) :
    (∑ r, ∑ i, ∑ j, f r i j) = ∑ i, ∑ j, ∑ r, f r i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem triple_bounds (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) (P : Idx → Idx → Idx → ℝ) :
    let q := ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t,
      (g x)⁻¹ i l * (g x)⁻¹ j d * (g x)⁻¹ r t * P r i j * P t l d
    let s := ∑ r, ∑ i, ∑ j, P r i j ^ 2
    Λ⁻¹ ^ 3 * s ≤ q ∧ q ≤ Λ ^ 3 * s := by
  let a := (g x)⁻¹
  let v (z : (Idx × Idx) × Idx) := P z.2 z.1.1 z.1.2
  have he : Comparison.contract (a ⊗ₖ a ⊗ₖ a) v =
      ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t, a i l * a j d * a r t * P r i j * P t l d := by
    simp only [Comparison.contract,Fintype.sum_prod_type,kronecker_apply,v]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      rotate (fun r l d => ∑ t, a i l * a j d * a r t * P r i j * P t l d)
  have hs : (∑ z, v z ^ 2) = ∑ r, ∑ i, ∑ j, P r i j ^ 2 := by
    simp only [Fintype.sum_prod_type,v]
    exact (rotate (fun r i j => P r i j ^ 2)).symm
  have hi := Comparison.inverse hg hx
  have h := ((hi.product hi).product hi).quad v
  rw [he,hs,← sq,← sq,← pow_succ,← pow_succ] at h
  exact h

theorem pairK_bounds (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) (P : Array3) :
    Λ⁻¹ ^ 2 * ‖P‖ ^ 2 ≤ pairK (g x)⁻¹ P P ∧ pairK (g x)⁻¹ P P ≤ Λ ^ 2 * ‖P‖ ^ 2 := by
  have h (p : Idx) := matrix_bounds hg hx (fun i j => P (p,i,j))
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,pairK]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun p _ => (h p).1),Finset.sum_le_sum (fun p _ => (h p).2)⟩

theorem pairH_bounds (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) (P : Array4) :
    Λ⁻¹ ^ 3 * ‖P‖ ^ 2 ≤ pairH (g x)⁻¹ P P ∧ pairH (g x)⁻¹ P P ≤ Λ ^ 3 * ‖P‖ ^ 2 := by
  have h (p : Idx) := triple_bounds hg hx (fun r i j => P (p,r,i,j))
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,pairH]
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun p _ => (h p).1),Finset.sum_le_sum (fun p _ => (h p).2)⟩

end Curvature.Restart.Exterior
