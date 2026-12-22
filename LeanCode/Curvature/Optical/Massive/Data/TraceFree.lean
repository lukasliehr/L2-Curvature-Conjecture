import Curvature.Optical.Massive.Data.Index
import Curvature.Optical.Massive.Data.Basic

/-!
# The orthogonal trace-free projection is parallel

For `st:ff110-1:data` the trace-free subbundle has two global
generators in the smooth frame. Show self-adjointness in the
array inner product and commute the projection with the connection
matrix acting in both covector slots.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace Word)
open Hodge.Components (action action_apply)

variable (𝕜 : Type*) [RCLike 𝕜]

local notation "Two" => Hodge.Components 𝕜 2

def stfPair (v : Fin 2 → 𝕜) : Two :=
  WithLp.toLp 2 fun w => !![v 0,v 1;v 1,-v 0] (w 0) (w 1)

theorem stfPair_apply (v : Fin 2 → 𝕜) (i j : Fin 2) :
    stfPair 𝕜 v ![i,j] = !![v 0,v 1;v 1,-v 0] i j := rfl

theorem stfPair_mem (v : Fin 2 → 𝕜) : stfPair 𝕜 v ∈ stf 𝕜 := by
  refine ⟨fun i j => ?_,?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  rw [Fin.sum_univ_two]
  exact add_neg_cancel _

/-- The two columns of the inverse are the diagonal difference
and the symmetric off-diagonal matrix. -/
def stfCoordinates : stf 𝕜 ≃ₗ[𝕜] (Fin 2 → 𝕜) where
  toFun u i := u.val ![0,i]
  invFun v := ⟨stfPair 𝕜 v,stfPair_mem 𝕜 v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  left_inv u := by
    apply Subtype.ext
    apply PiLp.ext
    intro w
    have he : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    rw [he]
    change stfPair 𝕜 (fun i => u.val ![0,i]) ![w 0,w 1] = _
    generalize w 0 = i
    generalize w 1 = j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact u.property.1 0 1
    have ht := u.property.2
    rw [Fin.sum_univ_two] at ht
    exact (eq_neg_of_add_eq_zero_right ht).symm

theorem stf_dimension : finrank 𝕜 (stf 𝕜) = 2 := by
  rw [(stfCoordinates 𝕜).finrank_eq,finrank_pi,Fintype.card_fin]

theorem inner_two (u v : Two) :
    ⟪u,v⟫_𝕜 = ∑ i : Fin 2, ∑ j : Fin 2, v ![i,j] * conj (u ![i,j]) := by
  rw [PiLp.inner_apply,← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (finTwoArrowEquiv (Fin 2)).symm (i,j) = ![i,j] := by
    apply (finTwoArrowEquiv (Fin 2)).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he,RCLike.inner_apply]

theorem stfProject_symm (u v : Two) :
    ⟪stfProject 𝕜 u,v⟫_𝕜 = ⟪u,stfProject 𝕜 v⟫_𝕜 := by
  rw [inner_two,inner_two]
  simp [Fin.sum_univ_two,stfProject_apply,map_ofNat]
  ring

theorem stfProject_idem (u : Two) :
    stfProject 𝕜 (stfProject 𝕜 u) = stfProject 𝕜 u := stfProject_fixed 𝕜 (stfProject_mem 𝕜 u)

theorem stfProject_orthogonal (u : Two) {v : Two} (hv : v ∈ stf 𝕜) :
    ⟪u - stfProject 𝕜 u,v⟫_𝕜 = 0 := by
  rw [inner_sub_left,stfProject_symm,stfProject_fixed 𝕜 hv,sub_self]

theorem action_two (B : Fin 2 → Fin 2 → ℝ) (u : Two) (i j : Fin 2) :
    action B u ![i,j] =
      (∑ k, B k i • u ![k,j]) + ∑ k, B k j • u ![i,k] := by
  have he (k : Fin 2) : Function.update ![i,j] 0 k = ![k,j] := by
    funext l
    fin_cases l <;> simp
  have hh (k : Fin 2) : Function.update ![i,j] 1 k = ![i,k] := by
    funext l
    fin_cases l <;> simp
  rw [action_apply,Fin.sum_univ_two]
  simp only [he,hh,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem stfProject_action (B : Fin 2 → Fin 2 → ℝ) (hB : ∀ i j, B i j = -B j i) (u : Two) :
    action B (stfProject 𝕜 u) = stfProject 𝕜 (action B u) := by
  have hz (i) : B i i = 0 := by linarith only [hB i i]
  apply PiLp.ext
  intro w
  have he : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [he]
  generalize w 0 = i
  generalize w 1 = j
  fin_cases i <;> fin_cases j <;>
    simp [stfProject_apply,action_two,Fin.sum_univ_two,hz,hB 1 0,RCLike.real_smul_eq_coe_mul] <;> ring

variable {K : ℝ} (L : Leaf K)

omit 𝕜 in
theorem stf_derivative {u : X → ListSpace 2} (hu : ContDiff ℝ ∞ u) (x v : X) :
    L.derivative (fun y => stfProject ℝ (u y)) x v =
      stfProject ℝ (L.derivative u x v) := by
  have hd := ((stfProject ℝ).hasFDerivAt.comp x
    (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  change L.derivative (stfProject ℝ ∘ u) x v = _
  rw [L.derivative_apply,L.derivative_apply,hd,ContinuousLinearMap.comp_apply,
    map_sub,Function.comp_apply]
  exact congrArg (_ - ·) (stfProject_action ℝ _ (L.omega_skew x v) (u x))

end Curvature.Optical.Massive
