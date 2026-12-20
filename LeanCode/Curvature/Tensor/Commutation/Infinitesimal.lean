import Curvature.Tensor.Derivative.Slots
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Commutators of the infinitesimal tensor powers

For Lemma 10.30 (`st:geometry:commutation`), differentiate the change of
frame identity at `P = 1 + t • A`. This calculation does not assume that
the frame change is invertible. It also works for empty words of indices.
-/

open Filter Module Finset
open scoped Topology

noncomputable section

namespace Curvature.Tensor

variable {ι κ : Type*}

theorem MatrixJet.add {P Q : ℝ → Matrix ι κ ℝ} {M M' N N' : Matrix ι κ ℝ}
    (h : MatrixJet P M M') (k : MatrixJet Q N N') :
    MatrixJet (fun t => P t + Q t) (M + N) (M' + N') :=
  ⟨by rw [h.value, k.value], fun i j => (h.deriv i j).add (k.deriv i j)⟩

theorem MatrixJet.sub {P Q : ℝ → Matrix ι κ ℝ} {M M' N N' : Matrix ι κ ℝ}
    (h : MatrixJet P M M') (k : MatrixJet Q N N') :
    MatrixJet (fun t => P t - Q t) (M - N) (M' - N') :=
  ⟨by rw [h.value, k.value], fun i j => (h.deriv i j).sub (k.deriv i j)⟩

theorem powerDifferential_smul (r : ℕ) (M A : Matrix ι κ ℝ) (t : ℝ) :
    powerDifferential r M (t • A) = t • powerDifferential r M A := by
  ext I J
  simp only [powerDifferential, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [DecidableEq ι]

theorem infinitesimal_add (r : ℕ) (A B : Matrix ι ι ℝ) :
    infinitesimal r (A + B) = infinitesimal r A + infinitesimal r B := by
  ext
  simp [infinitesimal, powerDifferential, mul_add, sum_add_distrib]

theorem infinitesimal_sub (r : ℕ) (A B : Matrix ι ι ℝ) :
    infinitesimal r (A - B) = infinitesimal r A - infinitesimal r B := by
  ext
  simp [infinitesimal, powerDifferential, mul_sub, sum_sub_distrib]

theorem MatrixJet.infinitesimal (r : ℕ) {P : ℝ → Matrix ι ι ℝ} {A D : Matrix ι ι ℝ}
    (h : MatrixJet P A D) :
    MatrixJet (fun t => Tensor.infinitesimal r (P t)) (Tensor.infinitesimal r A)
      (Tensor.infinitesimal r D) := by
  refine ⟨by rw [h.value], fun I J => ?_⟩
  simp only [Tensor.infinitesimal, powerDifferential, Matrix.of_apply]
  apply HasDerivAt.fun_sum
  intro i _
  exact (h.deriv _ _).const_mul _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem powerDifferential_commute (r : ℕ) (P : Matrix ι κ ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) :
    powerDifferential r P (P * B - A * P) =
      powerMatrix r P * infinitesimal r B - infinitesimal r A * powerMatrix r P := by
  have h := matrixJet_linear P (P * B - A * P)
  exact ((h.power r).unique (h.connection_power r) EventuallyEq.rfl).2

theorem infinitesimal_intertwine (r : ℕ) {P : Matrix ι κ ℝ} {A : Matrix ι ι ℝ}
    {B : Matrix κ κ ℝ} (h : P * B = A * P) :
    powerMatrix r P * infinitesimal r B = infinitesimal r A * powerMatrix r P := by
  apply sub_eq_zero.mp
  rw [← powerDifferential_commute r P A B, h, sub_self]
  ext
  simp [powerDifferential]

omit [Fintype ι] in
private theorem linear_power_variation (r : ℕ) (A C : Matrix ι ι ℝ) :
    MatrixJet (fun t : ℝ => t • powerDifferential r (1 + t • A) C) 0 (infinitesimal r C) := by
  refine ⟨by simp, fun I J => ?_⟩
  have hd : DifferentiableAt ℝ (fun t : ℝ => powerDifferential r (1 + t • A) C I J) 0 := by
    simp only [powerDifferential, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa only [one_mul, zero_mul, zero_smul, add_zero, Tensor.infinitesimal, Matrix.smul_apply,
    smul_eq_mul] using! (hasDerivAt_id' (0 : ℝ)).mul hd.hasDerivAt

/-- The linearization is a representation of the commutator algebra. -/
theorem infinitesimal_commutator (r : ℕ) (A B : Matrix ι ι ℝ) :
    infinitesimal r (A * B - B * A) =
      infinitesimal r A * infinitesimal r B - infinitesimal r B * infinitesimal r A := by
  have hP := (matrixJet_linear 1 A).power r
  have hB := matrixJet_const (infinitesimal r B)
  have hc := (hP.mul hB).sub (hB.mul hP)
  have he := (linear_power_variation r A (A * B - B * A)).unique hc
  have h : ∀ t : ℝ, (1 + t • A) * B - B * (1 + t • A) = t • (A * B - B * A) := by
    intro t
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have H := (he (.of_forall fun t => by
    dsimp only
    rw [← powerDifferential_commute r _ B B, h, powerDifferential_smul])).2
  simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using! H

end Curvature.Tensor
