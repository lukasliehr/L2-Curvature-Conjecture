import Curvature.Harmonic.Exterior
import Curvature.Harmonic.Exterior.Induction.Basic

/-!
# Homogeneous expansions of the exterior equations

For `st:a3-harmonic-order:coordinates`, the polynomial certificates
for the Christoffel symbols and the quadratic Ricci term imply
expansions with exactly the required derivative degree. Every
covariant differentiation includes all the existing covariant slots.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)

variable {u v : Expression} {d N : ℕ}

theorem scale (a : ℝ) (h : HasExpansion d N u) :
    HasExpansion d N (fun G J x => a * u G J x) := by
  have H := (HasExpansion.coefficient (MvPolynomial.C a)).mul h
  rw [zero_add,zero_add] at H
  exact H.congr (fun _ _ _ => by simp [coefficient])

theorem sub (hu : HasExpansion d N u) (hv : HasExpansion d N v) :
    HasExpansion d N (u-v) :=
  (hu.add (scale (-1) hv)).congr (fun _ _ _ => by simp [sub_eq_add_neg])

theorem finite_sum {ι : Type*} [Fintype ι] {U : ι → Expression}
    (hu : ∀ i, HasExpansion d N (U i)) :
    HasExpansion d N (fun G J x => ∑ i, U i G J x) :=
  (HasExpansion.sum Finset.univ (U := U) (fun i _ => hu i)).congr
    (fun _ _ _ => by simp only [Finset.sum_apply])

theorem polynomial {a : ℕ} {f : Mat 3 → RicciCoordinates.Jet 3 → ℝ}
    (h : RicciCoordinates.Bidegree a d f) :
    HasExpansion d d (fun G _ x => f (G x)⁻¹ (grad G x)) := by
  induction h with
  | matrix i j =>
    exact (HasExpansion.coefficient (MvPolynomial.X (i,j))).congr
      (fun _ _ _ => by simp [coefficient])
  | jet i j k => exact HasExpansion.factor ⟨.metric i j k,[]⟩
  | scale a _ ih => exact scale a ih
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact sub h₁ h₂
  | sum _ ih => exact finite_sum ih
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

def connection (k i j : Index) : Expression := fun G _ x => RicciCoordinates.Γ G k i j x

theorem connection_expansion (k i j : Index) : HasExpansion 1 1 (connection k i j) :=
  polynomial (RicciCoordinates.G_degree k i j)

def correction {m : ℕ} (u : (Fin m → Index) → Expression) (A : Fin (m+1) → Index) :
    Expression :=
  fun G J x => ∑ j : Fin m, ∑ k : Index,
    connection k (A 0) (Fin.tail A j) G J x * u (Function.update (Fin.tail A) j k) G J x

theorem correction_expansion {m : ℕ} {u : (Fin m → Index) → Expression}
    (h : ∀ i, HasExpansion d 1 (u i)) (A : Fin (m+1) → Index) :
    HasExpansion (d+1) 2 (correction u A) := by
  rw [Nat.add_comm d]
  exact finite_sum fun j => finite_sum fun k =>
    (connection_expansion k (A 0) (Fin.tail A j)).mul (h (Function.update (Fin.tail A) j k))

abbrev Base := Index → Index → Expression

def covariant (u : Base) : (m : ℕ) → (Fin (2+m) → Index) → Expression
  | 0, A => u (A 0) (A 1)
  | m+1, A => step (A 0) (covariant u m (Fin.tail A)) - correction (covariant u m) A

theorem covariant_expansion {u : Base} (h : ∀ i j, HasExpansion d 1 (u i j))
    (m : ℕ) (A : Fin (2+m) → Index) :
    HasExpansion (d+m) 1 (covariant u m A) := by
  induction m with
  | zero => exact h _ _
  | succ m ih =>
    exact sub ((ih (Fin.tail A)).differentiate (A 0))
      ((correction_expansion ih A).mono (by decide : 1 ≤ 2))

def slots (i j : Index) : (I : Word) → Fin (2+I.length) → Index
  | [] => ![i,j]
  | a::I => Fin.cons a (slots i j I)

theorem slots_head (a i j : Index) (I : Word) : slots i j (a::I) 0 = a := rfl

theorem slots_tail (a i j : Index) (I : Word) : Fin.tail (slots i j (a::I)) = slots i j I :=
  Fin.tail_cons _ _

end Curvature.Harmonic.ExteriorChart.Orders
