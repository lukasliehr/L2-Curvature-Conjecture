import Curvature.Einstein.Basic
import Curvature.LinearAlgebra.Inertia
import Mathlib.Analysis.Matrix.PosDef

/-!
# Time and space blocks of a symmetric coefficient matrix

For `st:einstein-a:regions` and `st:einstein-b:cone-speed`, the time
index is zero and spatial vectors are the last three entries. These
identities use ordinary real matrix products in the original indices.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

abbrev Vec (n : ℕ) := Fin n → ℝ

def prepend (s : ℝ) (x : Vec 3) : Vec 4 := Fin.cons s x

@[simp] theorem prepend_zero (s : ℝ) (x : Vec 3) : prepend s x 0 = s := rfl
@[simp] theorem prepend_succ (s : ℝ) (x : Vec 3) (i : Fin 3) : prepend s x i.succ = x i := rfl

theorem prepend_eta (x : Vec 4) : prepend (x 0) (Fin.tail x) = x := Fin.cons_self_tail x

theorem prepend_dot (s r : ℝ) (x y : Vec 3) :
    prepend s x ⬝ᵥ prepend r y = s * r + x ⬝ᵥ y := Fin.sum_univ_succ _

def block (a : ℝ) (b c : Vec 3) (W : Mat 3) : Mat 4 :=
  Matrix.of fun i => Fin.cases (prepend a b) (fun j => prepend (c j) (W j)) i

@[simp] theorem block_zero (a : ℝ) (b c : Vec 3) (W : Mat 3) :
    block a b c W 0 = prepend a b := rfl

@[simp] theorem block_succ (a : ℝ) (b c : Vec 3) (W : Mat 3) (i : Fin 3) :
    block a b c W i.succ = prepend (c i) (W i) := rfl

@[simp] theorem block_one : block 1 0 0 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply]
  exact (Fin.succ_ne_zero _).symm

@[simp] theorem block_transpose (a : ℝ) (b c : Vec 3) (W : Mat 3) :
    (block a b c W)ᵀ = block a c b Wᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

theorem block_mul (a d : ℝ) (b c e f : Vec 3) (W V : Mat 3) :
    block a b c W * block d e f V =
      block (a*d + b ⬝ᵥ f) (a • e + b ᵥ* V) (d • c + W *ᵥ f)
        (vecMulVec c e + W * V) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_succ,block_zero,prepend_succ,prepend_zero,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.add_apply,Matrix.vecMulVec_apply]
  · rfl
  · rfl
  · rw [mul_comm _ d]
    rfl
  · rfl

theorem block_mulVec (a : ℝ) (b c : Vec 3) (W : Mat 3) (s : ℝ) (x : Vec 3) :
    block a b c W *ᵥ prepend s x = prepend (a*s + b ⬝ᵥ x) (s • c + W *ᵥ x) := by
  funext i
  cases i using Fin.cases with
  | zero => exact prepend_dot a s b x
  | succ i =>
    change prepend (c i) (W i) ⬝ᵥ prepend s x = _
    rw [prepend_dot,mul_comm _ s]
    rfl

variable {w z : Mat 4}

theorem block_eq (hw : w.IsSymm) : block (w 0 0) (row w) (row w) (spatial w) = w := by
  ext i j
  cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> rfl
  | succ i =>
    cases j using Fin.cases with
    | zero => exact hw.apply i.succ 0
    | succ j => rfl

theorem spatial_symm (hw : w.IsSymm) : (spatial w).IsSymm :=
  hw.submatrix _

theorem split_mulVec (hw : w.IsSymm) (s : ℝ) (x : Vec 3) :
    w *ᵥ prepend s x = prepend (w 0 0*s + row w ⬝ᵥ x) (s • row w + spatial w *ᵥ x) := by
  conv_lhs => rw [← block_eq hw]
  exact block_mulVec ..

theorem solve (hz : z.IsSymm) (hu : IsUnit z) (r : ℝ) (y : Vec 3) :
    let v := z *ᵥ prepend r y
    z⁻¹ 0 0 * v 0 + row z⁻¹ ⬝ᵥ Fin.tail v = r ∧
      v 0 • row z⁻¹ + spatial z⁻¹ *ᵥ Fin.tail v = y := by
  intro v
  have he := split_mulVec hz.inv (v 0) (Fin.tail v)
  rw [prepend_eta,show v = z *ᵥ prepend r y from rfl,Matrix.mulVec_mulVec,
    z.nonsing_inv_mul (z.isUnit_iff_isUnit_det.mp hu),one_mulVec] at he
  exact ⟨congrFun he.symm 0,funext fun i => congrFun he.symm i.succ⟩

end Curvature.Einstein
