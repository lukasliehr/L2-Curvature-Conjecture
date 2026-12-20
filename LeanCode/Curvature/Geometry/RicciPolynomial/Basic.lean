import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The quadratic coordinate Ricci polynomial

Definition 17.19, `st:fm019-1:ricci-polynomial`. The two arrays are
independent. The derivative index is the first index of the second
array. Each repeated index in the blueprint appears in an explicit sum.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Jet (d : ℕ) := Fin d → Mat d

variable {d : ℕ}

/-- Euclidean length over all three ordered indices. -/
def jetNorm (H : Jet d) : ℝ := ‖WithLp.toLp 2 H‖

def D (B : Mat d) (H : Jet d) (i : Fin d) : Mat d := -(B * H i * B)

def L (H : Jet d) (i j l : Fin d) := H i j l + H j i l - H l i j

def G (B : Mat d) (H : Jet d) (k i j : Fin d) :=
  (1 / 2 : ℝ) * ∑ l, B k l * L H i j l

def firstD (B : Mat d) (H : Jet d) (i j : Fin d) :=
  (1 / 2 : ℝ) * ∑ k, ∑ l, D B H k k l * L H i j l

def traceProduct (B : Mat d) (H : Jet d) (i j : Fin d) :=
  ∑ k, ∑ a, G B H k k a * G B H a i j

def crossProduct (B : Mat d) (H : Jet d) (i j : Fin d) :=
  ∑ k, ∑ a, G B H k j a * G B H a i k

def gaugeD (B : Mat d) (H : Jet d) (i j : Fin d) :=
  ∑ a, ∑ b, D B H i a b * H a b j

def Q (B : Mat d) (H : Jet d) : Mat d :=
  Matrix.of fun i j => firstD B H i j + traceProduct B H i j - crossProduct B H i j -
    (1 / 2 : ℝ) * (gaugeD B H i j + gaugeD B H j i)

theorem Q_apply (B : Mat d) (H : Jet d) (i j : Fin d) :
    Q B H i j = firstD B H i j + traceProduct B H i j - crossProduct B H i j -
      (1 / 2 : ℝ) * (gaugeD B H i j + gaugeD B H j i) := rfl

theorem D_apply (B : Mat d) (H : Jet d) (i a b : Fin d) :
    D B H i a b = -(∑ e, ∑ c, B a c * H i c e * B e b) := by
  simp only [D, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]

theorem crossProduct_symm (B : Mat d) (H : Jet d) (i j : Fin d) :
    crossProduct B H i j = crossProduct B H j i := by
  unfold crossProduct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {H : Jet d} (hH : ∀ i, (H i).IsSymm)

include hH

theorem L_symm (i j l : Fin d) : L H i j l = L H j i l := by
  rw [L, L, (hH l).apply i j, add_comm]

theorem G_symm (B : Mat d) (k i j : Fin d) : G B H k i j = G B H k j i := by
  simp only [G, L_symm hH i j]

theorem Q_symm (B : Mat d) : (Q B H).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Q_apply, firstD, traceProduct, L_symm hH j i, G_symm hH B _ j i,
    crossProduct_symm B H j i, add_comm (gaugeD B H j i)]

end Curvature.RicciCoordinates
