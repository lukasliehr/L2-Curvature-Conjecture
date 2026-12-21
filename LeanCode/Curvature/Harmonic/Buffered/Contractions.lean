import Curvature.DivCurl.Components.Norm
import Curvature.Harmonic.Exterior
import Curvature.Extension.Ball.Density.Pointwise

/-!
# Christoffel and contraction bounds for a covariant two-tensor

For `st:fd036-1:buffered-chart-bounds` use the Frobenius matrix norm
in each derivative direction. Raising the final index of the lower
Christoffel symbols uses an operator bound on each individual vector.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

abbrev Array := Gradient 3 (Mat 3)

def array (F : Fin 3 → Fin 3 → Fin 3 → ℝ) : Array :=
  WithLp.toLp 2 fun i => Matrix.of (F i)

theorem array_sq (A : Array) :
    ‖A‖^2 = ∑ i, ∑ j, ∑ k, A i j k ^ 2 := by
  rw [Sobolev.gradient_norm_sq]
  simp only [frobenius_norm_sq]

theorem array_eq (A : Array) :
    ‖A‖ = arrayNorm (fun t : (Fin 3 × Fin 3) × Fin 3 => A t.1.1 t.1.2 t.2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (DivCurl.arrayNorm_nonneg _)).mp
  simp only [array_sq,DivCurl.arrayNorm_sq,Fintype.sum_prod_type]

theorem matrix_eq (K : Mat 3) :
    ‖K‖ = arrayNorm (fun t : Fin 3 × Fin 3 => K t.1 t.2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (DivCurl.arrayNorm_nonneg _)).mp
  simp only [frobenius_norm_sq,DivCurl.arrayNorm_sq,Fintype.sum_prod_type]

theorem flip₁ (A : Array) : ‖array (fun i j k => A j i k)‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [array_sq,array_sq,Finset.sum_comm]
  rfl

theorem flip₂ (A : Array) : ‖array (fun i j k => A i k j)‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [array_sq,array_sq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cycle (A : Array) : ‖array (fun i j k => A k i j)‖ = ‖A‖ :=
  (flip₂ (array (fun i j k => A j i k))).trans (flip₁ A)

def symbols (G : X → Mat 3) (x : X) := array fun i j k => Γ G k i j x

theorem raise_bound (H : Array) (A : Mat 3) (hh : ‖euclideanOperator A‖ ≤ 2) :
    ‖array (fun i j k => (1/2:ℝ) * ∑ l, A k l * H i j l)‖ ≤ ‖H‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [array_sq,array_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let v : X := WithLp.toLp 2 (H i j)
  have he : ‖(1/2:ℝ) • euclideanOperator A v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [(euclideanOperator A).le_of_opNorm_le hh v]
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  simp only [Sobolev.gradient_norm_sq,Real.norm_eq_abs,sq_abs] at hs
  exact hs

theorem symbols_bound (G : X → Mat 3) (x : X) (hi : ‖euclideanOperator (G x)⁻¹‖ ≤ 2) :
    ‖symbols G x‖ ≤ 3 * ‖D₁ G x‖ := by
  let A := D₁ G x
  let B := array fun i j k => A j i k
  let C := array fun i j k => A k i j
  refine (raise_bound (A+B-C) (G x)⁻¹ hi).trans ((norm_sub_le _ _).trans ?_)
  refine (add_le_add (norm_add_le A B) le_rfl).trans_eq ?_
  rw [show ‖B‖ = ‖A‖ from flip₁ A,show ‖C‖ = ‖A‖ from cycle A]
  change ‖A‖ + ‖A‖ + ‖A‖ = 3 * ‖A‖
  ring

def action (A : Array) (K : Mat 3) := array fun i j l => ∑ a, A i j a * K a l

theorem action_bound (A : Array) (K : Mat 3) : ‖action A K‖ ≤ ‖A‖ * ‖K‖ := by
  rw [array_eq,array_eq,matrix_eq]
  exact arrayNorm_contract (fun t : (Fin 3 × Fin 3) × Fin 3 => A t.1.1 t.1.2 t.2)
    (fun t : Fin 3 × Fin 3 => K t.1 t.2)

theorem correction_bound (A : Array) (K : Mat 3) :
    ‖action A K + array (fun i j l => action A Kᵀ i l j)‖ ≤ 2 * ‖A‖ * ‖K‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [flip₂,two_mul,add_mul]
  exact add_le_add (action_bound A K) ((action_bound A Kᵀ).trans_eq (by rw [frobenius_transpose]))

end Curvature.Harmonic.Buffered
