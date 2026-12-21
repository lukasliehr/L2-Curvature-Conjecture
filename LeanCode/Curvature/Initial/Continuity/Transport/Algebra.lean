import Curvature.Initial.Continuity.Rotation

/-!
# Orthogonal invariance of the graph contractions

Lemma 53.30. The matrix of a bilinear form changes on both lower
slots. Its contraction with the inverse induced metric therefore
has the same value also under an orientation-reversing change.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient q X N W)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form)
open Rotation (block block_apply block_orthogonal)

local notation "op" => euclideanOperator

section Matrix
variable {n : ℕ} {P : Mat n} (hp : Pᵀ * P = 1)

theorem column (Q : Mat n) (i j : Fin n) : op Q (axis i) j = Q j i := by
  simp [euclideanOperator_apply,axis]

theorem column_sum (Q : Mat n) (i : Fin n) : op Q (axis i) = ∑ j, Q j i • axis j := by
  simpa only [column] using (Sobolev.sum_coord_axis (op Q (axis i))).symm

theorem form_change (Q A : Mat n) (x y : Domain n) :
    form (Qᵀ * A * Q) x y = form A (op Q x) (op Q y) := by
  rw [Graph.form_inner,Graph.form_inner,euclideanOperator_mul,euclideanOperator_mul,
    real_inner_comm,real_inner_comm _ (op Q x),
    EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  let w := op A (op Q y)
  change x.ofLp ⬝ᵥ Qᵀ *ᵥ w.ofLp = (Q *ᵥ x.ofLp) ⬝ᵥ w.ofLp
  rw [dotProduct_mulVec,vecMul_transpose]

theorem transpose_apply (Q : Mat n) (p : Domain n) (i : Fin n) :
    op Qᵀ p i = ∑ j, Q j i * p j := rfl

theorem product_entry (Q A : Mat n) (i j : Fin n) :
    (Qᵀ * A * Q) i j = ∑ k, ∑ l, Q k i * (Q l j * A k l) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include hp

theorem transpose_left (x : Domain n) : op Pᵀ (op P x) = x := by
  rw [← euclideanOperator_mul,hp,euclideanOperator_one]

theorem transpose_right (x : Domain n) : op P (op Pᵀ x) = x := by
  rw [← euclideanOperator_mul,mul_eq_one_comm.mp hp,euclideanOperator_one]

theorem norm_map (x : Domain n) : ‖op P x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← gram_matrix_form,hp,matrix_form_inner]
  change ⟪x,op 1 x⟫ = _
  rw [euclideanOperator_one,real_inner_self_eq_norm_sq]

def iso : Domain n ≃ₗᵢ[ℝ] Domain n :=
  let L : Domain n →ₗᵢ[ℝ] Domain n :=
    { (op P).toLinearMap with norm_map' := norm_map hp }
  LinearIsometryEquiv.ofSurjective L (fun x => ⟨op Pᵀ x,transpose_right hp x⟩)

theorem inner_map (x y : Domain n) : ⟪op P x,op P y⟫ = ⟪x,y⟫ :=
  (iso hp).inner_map_map _ _

theorem inverse (A : Mat n) : (Pᵀ * A * P)⁻¹ = Pᵀ * A⁻¹ * P := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv hp,
    Matrix.inv_eq_right_inv hp,Matrix.mul_assoc]

end Matrix

theorem contraction {P : Mat 2} (hp : Pᵀ * P = 1) (A B : Mat 2) :
    Graph.trace (Pᵀ * A * P) (Pᵀ * B * P) = Graph.trace A B := by
  have he (G H : Mat 2) : Graph.trace G H = Matrix.trace (G⁻¹ᵀ * H) := by
    rw [Graph.trace,Matrix.trace,Finset.sum_comm]
    simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  have hm (X Y : Mat 2) : (Pᵀ * (X * P)) * (Pᵀ * Y * P) = Pᵀ * (X * Y) * P := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc X,← Matrix.mul_assoc P,← Matrix.mul_assoc P Pᵀ,
      mul_eq_one_comm.mp hp,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [he,he,inverse hp,Matrix.transpose_mul,Matrix.transpose_mul,transpose_transpose,hm,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hp,Matrix.one_mul]


variable {P : Mat 2} (hp : Pᵀ * P = 1)

theorem block_transpose (P : Mat 2) : (block P)ᵀ = block Pᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

include hp

theorem conormal (p : Plane) :
    op (block P) (q (op Pᵀ p)) = q p := by
  rw [Graph.q,Graph.q,block_apply,map_neg,transpose_right hp]

theorem tangent (p : Plane) (i : Fin 2) :
    op (block P) (X (op Pᵀ p) i) = ∑ j, P j i • X p j := by
  have he : ⟪p,op P (axis i)⟫ = op Pᵀ p i := by
    conv_lhs => lhs; rw [← transpose_right hp p]
    rw [inner_map hp]
    simp [axis,EuclideanSpace.inner_single_right]
  rw [Graph.X,block_apply,← he,← Graph.lift_apply,← Graph.lift_sum]
  simp only [column]

theorem scalar (G : Mat 3) (p : Plane) :
    W ((block P)ᵀ * G * block P) (op Pᵀ p) = W G p := by
  rw [Graph.W,Graph.W,inverse (block_orthogonal hp),form_change,conormal hp]

theorem normal (G : Mat 3) (p : Plane) :
    op (block P) (N ((block P)ᵀ * G * block P) (op Pᵀ p)) = N G p := by
  rw [Graph.N,Graph.N,scalar hp,map_smul,inverse (block_orthogonal hp),
    euclideanOperator_mul,euclideanOperator_mul,conormal hp,transpose_right (block_orthogonal hp)]

theorem induced (G : Mat 3) (p : Plane) :
    Graph.gamma ((block P)ᵀ * G * block P) (op Pᵀ p) = Pᵀ * Graph.gamma G p * P := by
  ext i j
  change form ((block P)ᵀ * G * block P) (X (op Pᵀ p) i) (X (op Pᵀ p) j) = _
  rw [form_change,tangent hp,tangent hp,product_entry]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
    Graph.gamma,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Curvature.Initial.Continuity.Transport
