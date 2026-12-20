import Curvature.Geometry.RicciCoordinates.Basic

/-!
# The trace and gauge contractions for the coordinate Ricci identity

The algebra is separated from differentiation. The Hessian has slots
`K p i j l`, with the two coordinate differentiation slots first.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ} {B : Mat d} {H : Jet d} {K : Fin d → Jet d}

def dG (B : Mat d) (H : Jet d) (K : Fin d → Jet d) (p k i j : Fin d) : ℝ :=
  G (D B H p) H k i j + G B (K p) k i j

def dT (B : Mat d) (H : Jet d) (K : Fin d → Jet d) (i j : Fin d) : ℝ :=
  (1/2:ℝ) * ((∑ a, ∑ b, D B H i a b * H j a b) + (∑ a, ∑ b, B a b * K i j a b))

def dM (B : Mat d) (H : Jet d) (K : Fin d → Jet d) (i j : Fin d) : ℝ :=
  gaugeD B H i j + ∑ a, ∑ b, B a b * K i a b j

def principal (B : Mat d) (K : Fin d → Jet d) (i j : Fin d) : ℝ :=
  ∑ a, ∑ b, B a b * K a b i j

theorem D_symm (hB : B.IsSymm) (hH : ∀ i, (H i).IsSymm) (i : Fin d) : (D B H i).IsSymm := by
  rw [Matrix.IsSymm, D, transpose_neg, transpose_mul, transpose_mul, hB.eq, (hH i).eq,
    Matrix.mul_assoc]

theorem G_trace (hB : B.IsSymm) (hH : ∀ i, (H i).IsSymm) (j : Fin d) :
    ∑ k, G B H k k j = (1/2:ℝ) * ∑ a, ∑ b, B a b * H j a b := by
  have he : (∑ a, ∑ b, B a b * H a j b) = ∑ a, ∑ b, B a b * H b a j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hB.apply a b, (hH b).apply a j]
  simp only [G, L, ← Finset.mul_sum]
  congr 1
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, he]
  ring

theorem dG_trace (hB : B.IsSymm) (hH : ∀ i, (H i).IsSymm)
    (hK : ∀ i j, (K i j).IsSymm) (i j : Fin d) :
    ∑ k, dG B H K i k k j = dT B H K i j := by
  simp only [dG, Finset.sum_add_distrib]
  rw [G_trace (D_symm hB hH i) hH, G_trace hB (hK i), dT, mul_add]

private theorem contracted_D (B : Mat d) (hH : ∀ i, (H i).IsSymm) (i j : Fin d) :
    (∑ a, ∑ b, D B H i a b * H j a b) = -((B * H i) * (B * H j)).trace := by
  have he : (∑ a, ∑ b, D B H i a b * H j a b) = (D B H i * H j).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(hH j).apply a b]
  rw [he, D, neg_mul, Matrix.trace_neg, Matrix.mul_assoc (B * H i)]

theorem dT_symm (B : Mat d) (hH : ∀ i, (H i).IsSymm) (hc : ∀ i j, K i j = K j i)
    (i j : Fin d) : dT B H K i j = dT B H K j i := by
  unfold dT
  rw [contracted_D B hH, contracted_D B hH, Matrix.trace_mul_comm, hc i j]

theorem product_exchange (B : Mat d) (hH : ∀ i, (H i).IsSymm) (i j : Fin d) :
    (∑ k, ∑ a, G B H k i a * G B H a k j) = crossProduct B H i j := by
  rw [crossProduct_symm]
  simp only [crossProduct, G_symm hH B _ _ j]

theorem principal_part (B : Mat d) (hK : ∀ i j, (K i j).IsSymm)
    (hc : ∀ i j, K i j = K j i) (i j : Fin d) :
    (∑ k, G B (K k) k i j) =
      (1/2:ℝ) * ((∑ a, ∑ b, B a b * K i a b j) +
        (∑ a, ∑ b, B a b * K j a b i) - principal B K i j) := by
  unfold G principal
  rw [← Finset.mul_sum]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hi : K a i j b = K i a b j := by rw [hc a i, (hK i a).apply b j]
  have hj : K a j i b = K j a b i := by rw [hc a j, (hK j a).apply b i]
  rw [L, hi, hj, mul_sub, mul_add]

theorem gauge_subtraction (B : Mat d) (H : Jet d) (hK : ∀ i j, (K i j).IsSymm)
    (hc : ∀ i j, K i j = K j i) (i j : Fin d) :
    (∑ k, dG B H K k k i j) - (1/2:ℝ) * (dM B H K i j + dM B H K j i) =
      -(1/2:ℝ) * principal B K i j + firstD B H i j -
        (1/2:ℝ) * (gaugeD B H i j + gaugeD B H j i) := by
  have he : ∑ k, G (D B H k) H k i j = firstD B H i j := by
    simp only [G, firstD, Finset.mul_sum]
  simp only [dG, Finset.sum_add_distrib, he, principal_part B hK hc, dM]
  ring

end Curvature.RicciCoordinates
