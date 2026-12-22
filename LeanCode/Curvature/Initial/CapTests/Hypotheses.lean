import Curvature.Initial.StructuredSymbol.Pair

/-!
# The normalized cap tests

Definition `st:fd084-1:cap-tests`. The two sides have distinct
inputs and transversality witnesses. All operators use the same
unitary prefactor on these sides. The symbol
bound is required only on its own side, with the same K as for
the two lapse powers.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CapTests
open Angular (Sphere Space)
open StructuredSymbol (Pair S2)
open DiagonalCaps (Geometry Caps Side)
open RicciCoordinates (Mat)
open Sobolev (classicalGradient)
open Differentiate (normalization)

def q (G : Geometry) (w : Sphere) (x : Space) : Space :=
  classicalGradient (G.phase w).u x

def Z (G : Geometry) (w : Sphere) (A : Mat 3) (x : Space) :=
  euclideanOperator A (q G w x)

structure Transverse {B : Caps} (G : Geometry) (side opposite : Side B)
    (δ : ℝ) (A : Mat 3) : Prop where
  skew : Aᵀ = -A
  norm : ‖euclideanOperator A‖ ≤ 1
  bound : ∀ x, ∀ w ∈ opposite.cap, δ ≤ ⟪q G w x,Z G side.center A x⟫

def NormalHessian (G : Geometry) (C₁ : ℝ) :=
  ∀ x : Space, ∀ w : Sphere, ∀ j : Fin 3,
    Coercivity.size (fun z => G.N z x j) 2 w ≤ 2 * C₁

structure Tests (P : Pair) (K Cco cT : ℝ) : Prop where
  size : P.E ≤ P.D
  one_le : 1 ≤ K
  coarea_pos : 0 < Cco
  left_C1 : P.pair.left.C1 P.G normalization K
  right_C1 : P.pair.right.C1 P.G normalization K
  left_C2 : P.pair.left.C2 P.G normalization Cco
  right_C2 : P.pair.right.C2 P.G normalization Cco
  left_S2 : S2 P.G P.b P.D normalization K P.pair.left
  right_S2 : S2 P.G P.c P.D normalization K P.pair.right
  hessian : NormalHessian P.G P.C₁
  transverse_pos : 0 < cT
  left_matrix : ∃ A, Transverse P.G P.pair.left P.pair.right (cT * P.d) A
  right_matrix : ∃ A, Transverse P.G P.pair.right P.pair.left (cT * P.d) A

theorem differential (G : Geometry) (w : Sphere) (x v : Space) :
    fderiv ℝ (G.phase w).u x v = ⟪q G w x,v⟫ := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    simp [q,classicalGradient,Sobolev.axis,EuclideanSpace.inner_single_right]

theorem Transverse.derivative {B : Caps} {G : Geometry} {s t : Side B} {δ : ℝ} {A : Mat 3}
    (h : Transverse G s t δ A) (x : Space) {w : Sphere} (hw : w ∈ t.cap) :
    δ ≤ fderiv ℝ (G.phase w).u x (Z G s.center A x) := by
  rw [differential]
  exact h.bound x w hw

theorem Tests.positive {P : Pair} {K Cco cT : ℝ} (h : Tests P K Cco cT) :
    0 < cT * P.d := mul_pos h.transverse_pos P.d_pos

end Curvature.Initial.CapTests
