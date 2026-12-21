import Curvature.Calculus.MatrixBounds
import Curvature.Parabolic.Graph.CoefficientMap.Basic

/-!
# The positive cone and its square root

For `st:fm096-1:matrix-roots` the domain is the real symmetric
subspace with the Frobenius norm. All matrix functions are total,
and their smoothness is asserted only on the open positive cone.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm symmetric)

variable {n : ℕ} {G : Sym n} {m M : ℝ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cone (n : ℕ) : Set (Sym n) := {G | G.val.PosDef}

def interval (n : ℕ) (m M : ℝ) : Set (Sym n) :=
  {G | ∀ v : V n, m*‖v‖^2 ≤ v.ofLp ⬝ᵥ G.val *ᵥ v.ofLp ∧
                   v.ofLp ⬝ᵥ G.val *ᵥ v.ofLp ≤ M*‖v‖^2}

theorem isOpen_cone (n : ℕ) : IsOpen (cone n) :=
  (Symmetric.isOpen_posDef (Fin n)).preimage
    (continuous_subtype_val.subtype_mk (fun G : Sym n => symm G))

theorem closed (n : ℕ) (m M : ℝ) : IsClosed (interval n m M) := by
  rw [interval,setOf_forall]
  refine isClosed_iInter fun v => ?_
  have hc : Continuous (fun G : Sym n => v.ofLp ⬝ᵥ G.val *ᵥ v.ofLp) :=
    continuous_const.dotProduct (continuous_subtype_val.matrix_mulVec continuous_const)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem compact (n : ℕ) (hm : 0 < m) (hM : m ≤ M) : IsCompact (interval n m M) := by
  apply (isCompact_closedBall (0 : Sym n) (√(n:ℝ)*M)).of_isClosed_subset (closed n m M)
  intro A hA
  exact mem_closedBall_zero_iff.mpr (MatrixBounds.elliptic (symm A) hm hM hA).1

theorem subset_cone (n : ℕ) (hm : 0 < m) : interval n m M ⊆ cone n := by
  intro A hA
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (symm A))
  intro x hx
  let v : V n := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  rw [star_trivial]
  exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hA v).1

def inverse (G : Sym n) : Mat n := G.val⁻¹
def density (G : Sym n) : ℝ := √G.val.det

open scoped MatrixOrder in
def root (G : Sym n) : Sym n :=
  symmetric (CFC.sqrt G.val) (isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G.val)).isHermitian)

def invRoot (G : Sym n) : Mat n := (root G).val⁻¹

open scoped MatrixOrder in
theorem root_val (G : Sym n) : (root G).val = CFC.sqrt G.val := rfl

open scoped MatrixOrder in
theorem root_sq (hG : G ∈ cone n) : (root G).val ^ 2 = G.val := by
  exact CFC.sq_sqrt G.val (show G.val.PosDef from hG).posSemidef.nonneg

open scoped MatrixOrder in
theorem root_pos (hG : G ∈ cone n) : root G ∈ cone n := by
  obtain ⟨Q,⟨hq,he⟩,_⟩ := MatrixBounds.square_root (show G.val.PosDef from hG)
  change (root G).val.PosDef
  rwa [root_val,← he,CFC.sqrt_sq Q hq.posSemidef.nonneg]

open scoped MatrixOrder in
theorem root_unique {Q : Mat n} (hq : Q.PosDef) (he : Q ^ 2 = G.val) :
    Q = (root G).val := by
  rw [root_val,← he,CFC.sqrt_sq Q hq.posSemidef.nonneg]

theorem invRoot_pos (hG : G ∈ cone n) : (invRoot G).PosDef :=
  (show (root G).val.PosDef from root_pos hG).inv

theorem invRoot_sq (hG : G ∈ cone n) : invRoot G ^ 2 = G.val⁻¹ := by
  rw [invRoot,Matrix.inv_pow',root_sq hG]

open scoped MatrixOrder in
theorem invRoot_eq (hG : G ∈ cone n) : invRoot G = CFC.sqrt G.val⁻¹ := by
  rw [← invRoot_sq hG,CFC.sqrt_sq _ (invRoot_pos hG).posSemidef.nonneg]

end Curvature.Alignment.MatrixRoots
