import Curvature.Optical.Hodge.Operators.Block
import Curvature.Optical.Massive.Data.TraceFree

/-!
# Rotation of the trace-free block

The orthonormal component space for `st:hodge:operators` uses the full
entry norm on the trace-free tensor. The covector action is the negative
of precomposition with the infinitesimal rotation in each slot. This
preserves the trace-free subspace.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf)
open Hodge (Components)

abbrev Covector := EuclideanSpace ℂ (Fin 2)
abbrev W₂ := WithLp 2 (stf ℂ × Covector)

def turnCovector : Covector →L[ℂ] Covector :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => -(∑ j, turn j i • u j)
    map_add' u v := by
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply,smul_add,Finset.sum_add_distrib,neg_add]
    map_smul' c u := by
      apply PiLp.ext
      intro i
      simp only [PiLp.smul_apply,RingHom.id_apply,smul_comm _ c,
        Finset.smul_sum,smul_neg] }

theorem turnCovector_apply (u : Covector) (i : Fin 2) :
    turnCovector u i = -(∑ j, turn j i • u j) := rfl

theorem turnCovector_entries (u : Covector) :
    turnCovector u 0 = -u 1 ∧ turnCovector u 1 = u 0 := by
  simp [turnCovector_apply,Fin.sum_univ_two,turn]

theorem turn_skew (i j : Fin 2) : turn i j = -turn j i := by
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem action₂_mem (u : stf ℂ) : Components.action turn u.val ∈ stf ℂ := by
  rw [← stfProject_fixed ℂ u.property,stfProject_action ℂ turn turn_skew]
  exact stfProject_mem ℂ _

def turnTensor : stf ℂ →L[ℂ] stf ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := -⟨_,action₂_mem u⟩
    map_add' u v := by
      apply Subtype.ext
      simp only [Submodule.coe_neg,Submodule.coe_add,Components.action_add,neg_add]
    map_smul' c u := by
      apply Subtype.ext
      simp only [Submodule.coe_neg,Submodule.coe_smul,Components.action_smul,smul_neg,
        RingHom.id_apply] }

theorem turnTensor_apply (u : stf ℂ) : (turnTensor u).val = -Components.action turn u.val := rfl

def rotation₂ : W₂ →L[ℂ] W₂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 (turnTensor u.ofLp.1, turnCovector u.ofLp.2)
    map_add' u v := by
      simp only [WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,map_add,← WithLp.toLp_add]
      rfl
    map_smul' c u := by
      simp only [WithLp.ofLp_smul,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,
        ← WithLp.toLp_smul]
      rfl }

theorem rotation₂_apply (u : W₂) :
    rotation₂ u = WithLp.toLp 2 (turnTensor u.ofLp.1, turnCovector u.ofLp.2) := rfl

end Curvature.Optical.Massive
