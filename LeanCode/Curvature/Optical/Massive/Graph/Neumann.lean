import Curvature.Sobolev.Operators
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Perturbing a surjective linear isometry by at most one half

For `st:fd110-1:graph`, only completeness of the source is used.
The bound also applies to the zero space.
-/

open scoped Ring
noncomputable section

namespace Curvature.Optical.Massive

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem neumann_half (T : E ≃ₗᵢ[ℂ] F) (δ : E →L[ℂ] F) (hδ : ‖δ‖ ≤ 1/2) :
    ∃ S : E ≃L[ℂ] F, (∀ x, S x = T x + δ x) ∧
      ‖S.symm.toContinuousLinearMap‖ ≤ 2 ∧ ‖S.toContinuousLinearMap‖ ≤ 3/2 := by
  let U := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let V := T.toContinuousLinearEquiv.toContinuousLinearMap
  let B := V + δ
  let D := U.comp δ
  have hu : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one fun x => by
    change ‖T.symm x‖ ≤ _
    rw [T.symm.norm_map,one_mul]
  have hv : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun x => by
    change ‖T x‖ ≤ _
    rw [T.norm_map,one_mul]
  have hd : ‖D‖ ≤ 1/2 :=
    (U.opNorm_comp_le δ).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg δ)).trans
      (by rw [one_mul]; exact hδ))
  let R := (1 + D)⁻¹ʳ
  obtain ⟨_,_,hl,hr,hn⟩ := Sobolev.neumann D (hd.trans_lt (by norm_num))
  have he (x : E) : (1 + D) x = U (B x) := by
    change x + T.symm (δ x) = T.symm (T x + δ x)
    rw [map_add,T.symm_apply_apply]
  have hi : Function.LeftInverse (R.comp U) B := by
    intro x
    rw [ContinuousLinearMap.comp_apply,← he]
    exact DFunLike.congr_fun hr x
  have hj : Function.RightInverse (R.comp U) B := by
    intro y
    apply T.symm.injective
    change U (B (R (U y))) = U y
    rw [← he]
    exact DFunLike.congr_fun hl (U y)
  refine ⟨ContinuousLinearEquiv.equivOfInverse B (R.comp U) hi hj,fun _ => rfl,?_,?_⟩
  · have hb : (1 - ‖D‖)⁻¹ ≤ 2 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    exact (R.opNorm_comp_le U).trans
      ((mul_le_of_le_one_right (norm_nonneg R) hu).trans (hn.trans hb))
  · exact (norm_add_le V δ).trans (by linarith)

end Curvature.Optical.Massive
