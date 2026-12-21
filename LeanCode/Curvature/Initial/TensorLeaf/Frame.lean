import Curvature.Sharp.Frame.Connection
import Curvature.Heat.Resolvent.Plane

/-!
# A global orthonormal frame on a comparable plane

Definition `st:fm068-1:leaf`. The triangular coframe is smooth
on the entire chart. No integrability of a frame derivative is
required for the fixed-leaf construction.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.TensorLeaf
open Heat.Plane (X Comparable)
open Sharp.Frame (Basis₂ Word ListSpace basis frameGradient Slot.action)

variable {c : ℝ} (P : Comparable c)

def frameMap (x : X) : X ≃ₗ[ℝ] X :=
  LinearEquiv.ofLinear ((P.read x)ᵀ).toEuclideanLin ((P.coframe x)ᵀ).toEuclideanLin
    (by
      ext1 v
      change WithLp.toLp 2 ((P.read x)ᵀ *ᵥ ((P.coframe x)ᵀ *ᵥ v.ofLp)) = v
      rw [mulVec_mulVec,← transpose_mul,P.coframe_read,transpose_one,one_mulVec])
    (by
      ext1 v
      change WithLp.toLp 2 ((P.coframe x)ᵀ *ᵥ ((P.read x)ᵀ *ᵥ v.ofLp)) = v
      rw [mulVec_mulVec,← transpose_mul,P.read_coframe,transpose_one,one_mulVec])

def e (x : X) : Basis₂ := basis.map (frameMap P x)

theorem e_apply (x : X) (i j : Fin 2) : e P x i j = P.read x i j := by
  rw [e,Basis.map_apply]
  change ((P.read x)ᵀ *ᵥ (basis i).ofLp) j = _
  simp [basis,EuclideanSpace.basisFun_apply,mulVec,dotProduct,mul_ite]

theorem smooth (i : Fin 2) : ContDiff ℝ ∞ (fun x => e P x i) :=
  (contDiff_piLp 2).mpr fun j => by simp_rw [e_apply]; exact P.read_smooth i j

theorem ortho (x : X) (i j : Fin 2) :
    P.g x (e P x i) (e P x j) = if i = j then 1 else 0 := by
  have hh : P.read x * P.matrix x * (P.read x)ᵀ = 1 := by
    rw [← P.coframe_gram,← Matrix.mul_assoc,P.read_coframe,Matrix.one_mul,
      ← transpose_mul,P.read_coframe,transpose_one]
  rw [← Matrix.one_apply,← hh]
  conv_lhs => rw [← Sobolev.sum_coord_axis (e P x i),← Sobolev.sum_coord_axis (e P x j)]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,e_apply,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum,Comparable.matrix,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- All indices are covariant. The empty list has a single scalar entry. -/
def entries (x : X) (m : ℕ) : Tensor X 0 m ≃ₗ[ℝ] ListSpace m :=
  (Tensor.components (e P x) 0 m).trans {
    toFun f := WithLp.toLp 2 fun w => f (Fin.elim0,w)
    invFun u := fun ij => u ij.2
    left_inv f := by
      funext ij
      exact congrArg f (Prod.ext (Subsingleton.elim _ _) rfl)
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem entries_pair (x : X) (m : ℕ) (u v : Tensor X 0 m) :
    Tensor.metricPair (P.riemannian.flat x) 0 m u v =
      ⟪entries P x m u,entries P x m v⟫_ℝ := by
  have he (i j) : P.riemannian.flat x (e P x i) (e P x j) =
      if i = j then 1 else 0 := ortho P x i j
  rw [Tensor.metricPair_ortho he,PiLp.inner_apply,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]
  exact Finset.sum_congr rfl fun _ _ => by rw [Real.inner_apply]; rfl

theorem entries_length (x : X) (m : ℕ) (u : Tensor X 0 m) :
    Tensor.metricNorm (P.riemannian.flat x) u = ‖entries P x m u‖ := by
  rw [Tensor.metricNorm,entries_pair,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def omega (x v : X) (i j : Fin 2) :=
  P.g x (frameGradient P (e P) x v j) (e P x i)

theorem omega_skew (x v : X) (i j : Fin 2) : omega P x v i j = -omega P x v j i := by
  let f := fun y => P.g y (e P y j) (e P y i)
  have he : f = fun _ => if j = i then 1 else 0 := funext fun _ => ortho P _ _ _
  have hz : fderiv ℝ f x v = 0 := by rw [he]; simp
  have hg := P.smooth.differentiable (by simp) x
  have hd (k) := (smooth P k).differentiable (by simp) x
  have h := (hg.hasFDerivAt.clm_apply (hd j).hasFDerivAt).clm_apply (hd i).hasFDerivAt
  have hh := DFunLike.congr_fun h.fderiv v
  change fderiv ℝ f x v = _ at hh
  simp only [hz,_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    P.chart.compatible (mem_univ x)] at hh
  unfold omega frameGradient
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,P.symm x _ (e P x j),P.symm x _ (e P x j)]
  linarith

theorem omega_smooth (v : X) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x => omega P x v i j) :=
  (P.smooth.clm_apply (((smooth P j).fderiv_right (by simp)).clm_apply contDiff_const |>.add
    (((contDiffOn_univ.mp P.chart.smooth_christoffel).clm_apply contDiff_const).clm_apply
      (smooth P j)))).clm_apply (smooth P i)

def linearGradient (x : X) (i : Fin 2) : X →L[ℝ] X :=
  fderiv ℝ (fun y => e P y i) x + (Chart.christoffel P.g x).flip (e P x i)

def correction {m : ℕ} (x v : X) (z : ListSpace m) := Sharp.Frame.Slot.action (omega P x v) z

end Curvature.Initial.TensorLeaf
