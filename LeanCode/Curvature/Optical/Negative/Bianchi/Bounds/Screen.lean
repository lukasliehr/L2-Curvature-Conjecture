import Curvature.Optical.Negative.Bianchi.Frame
import Curvature.Optical.Estimates.Screen

/-!
# Screen norms in the oriented Bianchi frame

In `st:mainresultpres:retained-null:bianchi` the pointwise one-form
norm becomes the Euclidean column norm and the two-form norm becomes
the Frobenius norm. The star acts on the first free slot and preserves
the column length.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J Square)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {o : f.Oriented} {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "One" => Tensor.Field (ℝ × E) (I × M) 0 1
local notation "Two" => Tensor.Field (ℝ × E) (I × M) 0 2

theorem Negative.screenNorm_nonneg (f : Negative a O) {r : ℕ}
    (u : Tensor.Field (ℝ × E) (I × M) 0 r) (p : I × M) :
    0 ≤ f.screenNorm u p := Real.sqrt_nonneg _

namespace Bianchi.Frame

variable (F : Frame f o p)

def column (u : One) : EuclideanSpace ℝ Index := WithLp.toLp 2 (F.comp u)

def block (H : Two) : Square := Matrix.of (F.matrix H)

theorem one_sq (u : One) : f.screenNorm u p ^ 2 = ∑ i, F.comp u i ^ 2 := by
  letI := tangent_finite A p
  rw [f.screenNorm_sq F.hp,ScreenField.normSq,← f.screen.trace_outer F.hp,
    f.screen.trace_sum F.hp (F.ortho F.mem)]
  exact Finset.sum_congr rfl fun i _ => by rw [f.screen.outer_apply,F.basis_val,sq]; rfl

theorem two_sq (H : Two) : f.screenNorm H p ^ 2 = ∑ i, ∑ j, F.matrix H i j ^ 2 := by
  letI := tangent_finite A p
  rw [f.screenNorm_sq F.hp,ScreenField.normSq,f.screen.pair_sum F.hp (F.ortho F.mem)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [F.basis_val,F.basis_val,sq]
  rfl

theorem norm_column (u : One) : ‖F.column u‖ = f.screenNorm u p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (f.screenNorm_nonneg u p)).mp
  rw [EuclideanSpace.real_norm_sq_eq,F.one_sq]
  rfl

theorem norm_block (H : Two) : ‖F.block H‖ = f.screenNorm H p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (f.screenNorm_nonneg H p)).mp
  rw [frobenius_norm_sq,F.two_sq]
  rfl

theorem column_dot (H : Two) (u : One) :
    F.column (f.screen.dot H u) = euclideanOperator (F.block H) (F.column u) := by
  apply PiLp.ext
  intro i
  exact F.dot H u i

include F in
theorem norm_star (u : One) : f.screenNorm (f.star o u) p = f.screenNorm u p := by
  apply (sq_eq_sq₀ (f.screenNorm_nonneg _ _) (f.screenNorm_nonneg _ _)).mp
  rw [F.one_sq,F.one_sq]
  simp [Fin.sum_univ_two,F.star,J,add_comm]

include F in
theorem norm_dot (H : Two) (u : One) :
    f.screenNorm (f.screen.dot H u) p ≤ f.screenNorm H p * f.screenNorm u p := by
  rw [← F.norm_column,← F.norm_block,← F.norm_column,F.column_dot]
  exact (TwoScreen.screen_matrix_bounds _ _).1

theorem trace_block (H : Two) : (F.block H).trace = f.screen.trace H p :=
  (F.trace H).symm

include F in
theorem norm_trace (H : Two) :
    |f.screen.trace H p| ≤ Real.sqrt 2 * f.screenNorm H p := by
  rw [← F.trace_block,← F.norm_block]
  exact (TwoScreen.screen_matrix_bounds _ 0).2.1

theorem block_traceFree (H : Two) :
    F.block (f.screen.traceFree H) =
      F.block H - ((2 : ℝ)⁻¹ * (F.block H).trace) • (1 : Square) := by
  letI := tangent_finite A p
  ext i j
  have he := f.screen.traceFree_apply f.dimension_four H (F.basis F.mem i) (F.basis F.mem j)
  rw [F.ortho F.mem i j,F.basis_val,F.basis_val] at he
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,F.trace_block]
  rw [div_eq_inv_mul] at he
  exact he

include F in
theorem norm_traceFree (H : Two) : f.screenNorm (f.screen.traceFree H) p ≤ f.screenNorm H p := by
  rw [← F.norm_block,← F.norm_block,F.block_traceFree]
  exact (TwoScreen.screen_matrix_bounds _ 0).2.2

theorem block_chiBar :
    F.block f.chiBar = -F.block f.chi - (2 : ℝ) • F.block f.kP := by
  letI := tangent_finite A p
  ext i j
  have h := f.chiBar_eq F.hp (F.basis F.mem i) (F.basis F.mem j)
  rw [F.basis_val,F.basis_val] at h
  rw [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  exact h

include F in
theorem norm_chiBar :
    f.screenNorm f.chiBar p ≤ f.screenNorm f.chi p + 2 * f.screenNorm f.kP p := by
  rw [← F.norm_block,F.block_chiBar]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    F.norm_block,F.norm_block]

end Bianchi.Frame
end Curvature.Optical
