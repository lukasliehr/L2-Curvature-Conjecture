import Curvature.Einstein.CanonicalData.Diagonal
import Curvature.Einstein.Cauchy

/-!
# Canonical wave data on a spatial patch

Definition 27.13 (`st:einstein-a:canonical-data`). The metric has one
continuous derivative and the second form is continuous. The formulas
are evaluated only on the patch. Symmetrization gives a total function
into the symmetric matrices, including outside the patch.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData
open Sobolev (axis)

abbrev Field := SpatialVector → Mat 3

structure Patch (U : Set SpatialVector) (h k : Field) : Prop where
  openSet : IsOpen U
  metric : ∀ i j, ContDiffOn ℝ 1 (fun x => h x i j) U
  second : ∀ i j, ContinuousOn (fun x => k x i j) U
  positive : ∀ x ∈ U, (h x).PosDef
  symmetric : ∀ x ∈ U, (k x).IsSymm

def trace (h k : Field) (x : SpatialVector) : ℝ :=
  ∑ i, ∑ j, (h x)⁻¹ i j * k x i j

def dh (h : Field) (x : SpatialVector) (i j k : Fin 3) : ℝ :=
  fderiv ℝ (fun y => h y j k) x (axis i)

def shift (h : Field) (x : SpatialVector) (i : Fin 3) : ℝ :=
  ∑ j, ∑ l, (h x)⁻¹ j l * (dh h x j l i - (1/2:ℝ) * dh h x i j l)

def symmetrize {n : ℕ} (A : Mat n) : Sym n :=
  symmetric ((1/2:ℝ) • (A + Aᵀ))
    (by rw [Matrix.IsSymm,transpose_smul,transpose_add,transpose_transpose,add_comm])

theorem symmetrize_eq {n : ℕ} {A : Mat n} (ha : A.IsSymm) : (symmetrize A).val = A := by
  change (1/2:ℝ) • (A + Aᵀ) = A
  rw [ha.eq,← two_smul ℝ A,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

def g₀ (h : Field) (x : SpatialVector) : Sym 4 := diag (symmetrize (h x))

def g₁ (h k : Field) (x : SpatialVector) : Sym 4 :=
  symmetrize (block (2 * trace h k x) (shift h x) (shift h x) ((-2:ℝ) • k x))

def data (h k : Field) : (SpatialVector → Sym 4) × (SpatialVector → Sym 4) :=
  (g₀ h,g₁ h k)

private theorem continuous_matrix_on {n : ℕ} {U : Set SpatialVector}
    {f : SpatialVector → Mat n} (hf : ∀ i j, ContinuousOn (fun x => f x i j) U) :
    ContinuousOn f U := by
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_matrix fun i j => (hf i j).restrict

namespace Patch

variable {U : Set SpatialVector} {h k : Field} (p : Patch U h k) {x : SpatialVector}

include p

theorem metric_symm (hx : x ∈ U) : (h x).IsSymm :=
  isHermitian_iff_isSymm.mp (p.positive x hx).isHermitian

theorem g₀_val (hx : x ∈ U) : (g₀ h x).val = block (-1) 0 0 (h x) := by
  rw [g₀,diag_val,symmetrize_eq (p.metric_symm hx)]

theorem g₀_inv (hx : x ∈ U) : (g₀ h x).val⁻¹ = block (-1) 0 0 (h x)⁻¹ := by
  have hp : (symmetrize (h x)).val.PosDef := by
    rw [symmetrize_eq (p.metric_symm hx)]
    exact p.positive x hx
  rw [g₀,diag_inv hp,symmetrize_eq (p.metric_symm hx)]

theorem g₀_admissible (hx : x ∈ U) : g₀ h x ∈ admissible := by
  apply diag_admissible
  rw [symmetrize_eq (p.metric_symm hx)]
  exact p.positive x hx

theorem g₁_val (hx : x ∈ U) :
    (g₁ h k x).val =
      block (2 * trace h k x) (shift h x) (shift h x) ((-2:ℝ) • k x) := by
  apply symmetrize_eq
  rw [Matrix.IsSymm,block_transpose,((p.symmetric x hx).smul _).eq]

theorem metric_continuous : ContinuousOn h U :=
  continuous_matrix_on fun i j => (p.metric i j).continuousOn

theorem inverse_continuous : ContinuousOn (fun x => (h x)⁻¹) U :=
  (matrix_inverse_smooth _).2.1.continuousOn.comp p.metric_continuous
    (fun x hx => (p.positive x hx).det_pos.ne')

theorem partial_continuous (i j l : Fin 3) :
    ContinuousOn (fun x => dh h x i j l) U :=
  ((p.metric j l).continuousOn_fderiv_of_isOpen p.openSet le_rfl).clm_apply continuousOn_const

theorem trace_continuous : ContinuousOn (trace h k) U :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).comp_continuousOn p.inverse_continuous).mul (p.second i j)

theorem shift_continuous (i : Fin 3) : ContinuousOn (fun x => shift h x i) U :=
  continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun l _ =>
    ((continuous_id.matrix_elem j l).comp_continuousOn p.inverse_continuous).mul
      ((p.partial_continuous j l i).sub (continuousOn_const.mul (p.partial_continuous i j l)))

theorem g₀_continuous : ContinuousOn (g₀ h) U := by
  apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
  apply ContinuousOn.congr (f := fun x => block (-1) 0 0 (h x)) _ (fun x hx => p.g₀_val hx)
  apply continuous_matrix_on
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (p.metric _ _).continuousOn

theorem g₁_continuous : ContinuousOn (g₁ h k) U := by
  apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
  apply ContinuousOn.congr (f := fun x => block (2 * trace h k x) (shift h x) (shift h x)
    ((-2:ℝ) • k x)) _ (fun x hx => p.g₁_val hx)
  apply continuous_matrix_on
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact continuousOn_const.mul p.trace_continuous
  · rename_i r
    exact p.shift_continuous r
  · rename_i r
    exact p.shift_continuous r
  · rename_i r l
    exact continuousOn_const.mul (p.second r l)

/-- The coefficient region bound on the initial slice. -/
theorem g₀_mem {Λ : ℝ} (hΛ : 1 ≤ Λ) (hx : x ∈ U)
    (ha : ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ h x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ h x *ᵥ v.ofLp ≤ Λ * ‖v‖^2) : g₀ h x ∈ canonicalSet Λ := by
  apply diag_mem hΛ
  rw [symmetrize_eq (p.metric_symm hx)]
  exact ha

end Patch
end Curvature.Einstein.CanonicalData
