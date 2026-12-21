import Curvature.Einstein.Signature
import Curvature.Wave.System.Basic
import Curvature.Analysis.MatrixEstimates

/-!
# Scalar blocks and the q-component Euclidean system

The state of `st:einstein-a:frozen-system` uses five successive rows
of q real entries. Reading one entry in each row gives an orthogonal
decomposition into q copies of the scalar reduction. The resulting
operators act on the Euclidean state space used by the wave solver.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Operator Point)

abbrev State (q : ℕ) := Eucl (5*q)

variable {q : ℕ}

def index (i : Fin 5) (k : Fin q) := finProdFinEquiv (i,k)

def column (U : State q) (k : Fin q) : Eucl 5 :=
  WithLp.toLp 2 fun i => U (index i k)

@[simp] theorem column_apply (U : State q) (k : Fin q) (i : Fin 5) :
    column U k i = U (index i k) := rfl

theorem state_ext {U V : State q} (h : ∀ i k, U (index i k) = V (index i k)) : U = V := by
  ext j
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := 5) (n := q)).surjective j
  exact h i k

theorem inner_eq_sum (U V : State q) :
    ⟪U,V⟫ = ∑ k, ⟪column U k,column V k⟫ := by
  simp only [PiLp.inner_apply]
  rw [← (finProdFinEquiv (m := 5) (n := q)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem norm_sq (U : State q) : ‖U‖^2 = ∑ k, ‖column U k‖^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_eq_sum _ _

/-- Scalar matrix tensored with the identity in the fibre slot. -/
def matrix (q : ℕ) : Mat 5 →ₗ[ℝ] Mat (5*q) where
  toFun M := Matrix.of fun i j =>
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

@[simp] theorem matrix_apply (M : Mat 5) (i j : Fin 5) (k l : Fin q) :
    matrix q M (index i k) (index j l) = if k = l then M i j else 0 := by
  change (if (finProdFinEquiv.symm (index i k)).2 = (finProdFinEquiv.symm (index j l)).2 then
    M (finProdFinEquiv.symm (index i k)).1 (finProdFinEquiv.symm (index j l)).1 else 0) = _
  simp [index]

def tensor (q : ℕ) : Mat 5 →L[ℝ] Operator (5*q) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (5*q))).toAlgEquiv.toLinearMap.comp
    (matrix q)).toContinuousLinearMap

theorem tensor_apply (M : Mat 5) (U : State q) :
    tensor q M U = (matrix q M).toEuclideanLin U := rfl

theorem column_tensor (M : Mat 5) (U : State q) (k : Fin q) :
    column (tensor q M U) k = M.toEuclideanLin (column U k) := by
  ext i
  rw [column_apply,tensor_apply]
  change ((matrix q M) *ᵥ U.ofLp) (index i k) = (M *ᵥ (column U k).ofLp) i
  simp only [Matrix.mulVec,dotProduct]
  rw [← (finProdFinEquiv (m := 5) (n := q)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ l, matrix q M (index i k) (index j l) * U (index j l) = _
  simp only [matrix_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem inner_tensor (M : Mat 5) (U V : State q) :
    ⟪U,tensor q M V⟫ = ∑ k, ⟪column U k,M.toEuclideanLin (column V k)⟫ := by
  rw [inner_eq_sum]
  simp only [column_tensor]

theorem matrix_symm (q : ℕ) {M : Mat 5} (hM : M.IsSymm) : (matrix q M).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := 5) (n := q)).surjective i
  obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv (m := 5) (n := q)).surjective j
  change matrix q M (index j l) (index i k) = matrix q M (index i k) (index j l)
  simp only [matrix_apply,hM.apply i j,eq_comm (a := l)]

theorem tensor_selfAdjoint (q : ℕ) {M : Mat 5} (hM : M.IsSymm) :
    IsSelfAdjoint (tensor q M) :=
  LinearMap.IsSymmetric.isSelfAdjoint (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (matrix_symm q hM)))

/-- Separate the undifferentiated component from the four derivative rows. -/
def bordered (s : ℝ) (b : Vec 4) (D : Mat 4) : Mat 5 :=
  Matrix.of fun i => Fin.cases (Fin.cons s b) (fun j => Fin.cons 0 (D j)) i

def scalarA₀ (z : Mat 4) : Mat 5 :=
  bordered 1 0 (block (-(z⁻¹ 0 0)) 0 0 (spatial z⁻¹))

def scalarA (z : Mat 4) (j : Fin 3) : Mat 5 :=
  bordered 0 0 (block (-2 * row z⁻¹ j) (-(spatial z⁻¹ j)) (-(spatial z⁻¹ j)) 0)

def scalarB : Mat 5 := bordered 0 (prepend (-1) 0) 0

def A₀ (q : ℕ) (z : Mat 4) : Operator (5*q) := tensor q (scalarA₀ z)

def A (q : ℕ) (z : Mat 4) (j : Fin 3) : Operator (5*q) := tensor q (scalarA z j)

def B (q : ℕ) : Operator (5*q) := tensor q scalarB

def system (q : ℕ) (z : Point 3 → Mat 4) : Wave.System 3 (5*q) where
  A₀ p := A₀ q (z p)
  A j p := A q (z p) j
  B _ := B q

end Curvature.Einstein.Frozen
