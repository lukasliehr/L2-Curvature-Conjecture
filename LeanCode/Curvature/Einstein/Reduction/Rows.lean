import Curvature.Einstein.EndClass
import Curvature.Einstein.Frozen.State

/-!
# Four derivative rows in Euclidean coordinates

For `st:fd029-1:reduction-coefficients`, use an orthonormal basis of the
ten-dimensional symmetric subspace with its full entry metric. This
identifies the state with the forty-component Euclidean wave fibre.
Row zero is the time derivative and the successor rows are spatial.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Reduction

open Wave (Eucl Operator)

abbrev E := EndClass.Fibre
abbrev State := Eucl 40
abbrev Op := Operator 40

theorem dimension : finrank ℝ E = 10 :=
  (entryEquiv 4).symm.toLinearEquiv.finrank_eq.trans sym_finrank

def basis : OrthonormalBasis (Fin 10) ℝ E :=
  (stdOrthonormalBasis ℝ E).reindex (finCongr dimension)

def decode : E ≃L[ℝ] Sym 4 := (entryEquiv 4).symm

def index (i : Fin 4) (k : Fin 10) : Fin 40 := finProdFinEquiv (i,k)

def entries (i : Fin 4) : State →L[ℝ] Eucl 10 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => WithLp.toLp 2 fun k => U (index i k)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def row (i : Fin 4) : State →L[ℝ] E :=
  basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (entries i)

@[simp] theorem repr_row (i : Fin 4) (U : State) : basis.repr (row i U) = entries i U :=
  basis.repr.apply_symm_apply _

theorem state_ext {U V : State} (h : ∀ i, row i U = row i V) : U = V := by
  ext j
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := 10)).surjective j
  have he := congrArg basis.repr (h i)
  rw [repr_row,repr_row] at he
  exact congrArg (fun x : Eucl 10 => x k) he

private def put (u : Fin 4 → E) : State :=
  WithLp.toLp 2 fun j => basis.repr (u ((finProdFinEquiv (m := 4) (n := 10)).symm j).1) ((finProdFinEquiv (m := 4) (n := 10)).symm j).2

private theorem row_put (u : Fin 4 → E) (i : Fin 4) : row i (put u) = u i := by
  apply basis.repr.injective
  rw [repr_row]
  ext k
  change basis.repr (u ((finProdFinEquiv (m := 4) (n := 10)).symm (index i k)).1)
    ((finProdFinEquiv (m := 4) (n := 10)).symm (index i k)).2 = _
  simp only [index,Equiv.symm_apply_apply]

def pack : (Fin 4 → E) ≃L[ℝ] State :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := put
    invFun := fun U i => row i U
    left_inv := fun u => funext (row_put u)
    right_inv := fun U => state_ext fun _ => row_put _ _
    map_add' := fun u v => state_ext fun i => by rw [row_put,map_add,row_put,row_put]; rfl
    map_smul' := fun c u => state_ext fun i => by rw [row_put,map_smul,row_put]; rfl }

@[simp] theorem row_pack (u : Fin 4 → E) (i : Fin 4) : row i (pack u) = u i := row_put u i

@[simp] theorem pack_row (U : State) : pack (fun i => row i U) = U := pack.apply_symm_apply U

def toJet : State ≃L[ℝ] FirstJet :=
  pack.symm.trans (ContinuousLinearEquiv.piCongrRight fun _ => decode)

@[simp] theorem toJet_apply (U : State) (i : Fin 4) : toJet U i = decode (row i U) := rfl

theorem norm_sq (U : State) : ‖U‖^2 = ∑ i, ‖row i U‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,← (finProdFinEquiv (m := 4) (n := 10)).sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← basis.repr.norm_map (row i U),repr_row,EuclideanSpace.real_norm_sq_eq]
    rfl

theorem norm_toJet (U : State) : jetNorm (toJet U) = ‖U‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change jetNorm (toJet U)^2 = ‖U‖^2
  rw [jetNorm_sq,norm_sq]
  simp only [toJet_apply,decode,← norm_entryEquiv,ContinuousLinearEquiv.apply_symm_apply]

theorem row_le (i : Fin 4) (U : State) : ‖row i U‖ ≤ ‖U‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact Finset.single_le_sum (f := fun j => ‖row j U‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Embed the derivative rows by setting the undifferentiated component to zero. -/
def inject : State →L[ℝ] Frozen.State 10 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => Frozen.pack 0 (entries 0 U) (fun j => entries j.succ U)
    map_add' := fun U V => by
      rw [Frozen.pack_add,zero_add,map_add]
      congr
    map_smul' := fun c U => by
      rw [Frozen.pack_smul,smul_zero,map_smul]
      congr }

theorem inject_apply (U : State) :
    inject U = Frozen.pack 0 (entries 0 U) (fun j => entries j.succ U) := rfl

theorem inject_component (U : State) (i : Fin 4) :
    Frozen.component i.succ (inject U) = entries i U := by
  rw [inject_apply]
  cases i using Fin.cases
  · exact Frozen.component_v ..
  · exact Frozen.component_w ..

theorem inject_inner (U V : State) : ⟪inject U,inject V⟫ = ⟪U,V⟫ := by
  have he (k : Fin 10) : ⟪Frozen.column (inject U) k,Frozen.column (inject V) k⟫ =
      ∑ i, ⟪V (index i k),U (index i k)⟫ := by
    rw [PiLp.inner_apply,Fin.sum_univ_succ]
    have hz (X : State) : Frozen.column (inject X) k 0 = 0 := by
      rw [inject_apply,Frozen.column_apply,Frozen.pack_apply]
      rfl
    rw [hz,hz,inner_zero_left,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi (X : State) : Frozen.column (inject X) k i.succ = X (index i k) :=
      congrArg (fun y : Eucl 10 => y k) (inject_component X i)
    rw [hi,hi,real_inner_comm]
  rw [Frozen.inner_eq_sum]
  simp_rw [he]
  rw [real_inner_comm V U,PiLp.inner_apply,← (finProdFinEquiv (m := 4) (n := 10)).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem inject_norm (U : State) : ‖inject U‖ = ‖U‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inject_inner]

end Curvature.Einstein.Reduction
