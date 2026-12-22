import Curvature.Sharp.OffDiagonal.Abstract
import Curvature.Heat.Scale.Operators.Dilation

/-!
# Isometric coordinates for the comparison

Carry a complete block resolution through an isometric change of
pivot. The same change leaves the interpolation size unchanged
whenever the two endpoint inclusions commute.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal
open Curvature.Interpolation (Pair inclusion)

variable {E Y V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem size_iso (e : E ≃ₗᵢ[ℝ] Y) (i : V →L[ℝ] E) (j : V →L[ℝ] Y)
    (hi : Function.Injective i) (hj : Function.Injective j) (he : ∀ v, e (i v) = j v)
    (s : ℝ) (x : E) :
    (inclusion j.toLinearMap hj).size s (e x) = (inclusion i.toLinearMap hi).size s x := by
  have hf : Pair.Transfers (inclusion i.toLinearMap hi) (inclusion j.toLinearMap hj) 1 1 x (e x) := by
    intro u v huv
    change u + i v = x at huv
    refine ⟨e u,v,?_,by rw [e.norm_map,one_mul],by rw [one_mul]⟩
    change e u + j v = e x
    rw [← he,← map_add,huv]
  have hb : Pair.Transfers (inclusion j.toLinearMap hj) (inclusion i.toLinearMap hi) 1 1 (e x) x := by
    intro u v huv
    change u + j v = e x at huv
    refine ⟨e.symm u,v,?_,by rw [e.symm.norm_map,one_mul],by rw [one_mul]⟩
    change e.symm u + i v = x
    apply e.injective
    rw [map_add,LinearIsometryEquiv.apply_symm_apply,he,huv]
  apply le_antisymm
  · simpa only [max_self,ENNReal.ofReal_one,one_mul] using
      hf.size_max (Pair.mem_inclusion _ x) zero_le_one s
  · simpa only [max_self,ENNReal.ofReal_one,one_mul] using
      hb.size_max (Pair.mem_inclusion _ (e x)) zero_le_one s

namespace Data
variable (P : Data Y) (e : E ≃ₗᵢ[ℝ] Y)

def pull : Data E where
  size x := P.size (e x)
  band j := e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv (P.band j)
  wide j := e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv (P.wide j)
  contract j x := by
    change ‖e.symm (P.band j (e x))‖ₑ ≤ ‖x‖ₑ
    rw [e.symm.enorm_map]
    exact (P.contract j _).trans_eq (e.enorm_map _)
  symmetric j x y := by
    change ⟪e.symm (P.band j (e x)),y⟫_ℝ = ⟪x,e.symm (P.band j (e y))⟫_ℝ
    rw [← e.inner_map_map,← e.inner_map_map x,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,P.symmetric]
  wide_symmetric j x y := by
    change ⟪e.symm (P.wide j (e x)),y⟫_ℝ = ⟪x,e.symm (P.wide j (e y))⟫_ℝ
    rw [← e.inner_map_map,← e.inner_map_map x,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,P.wide_symmetric]
  restore j x := by
    change e.symm (P.wide j (e (e.symm (P.band j (e x))))) = e.symm (P.band j (e x))
    rw [LinearIsometryEquiv.apply_symm_apply,P.restore]
  sum x := by
    have h := (P.sum (e x)).map e.symm.toLinearEquiv.toLinearMap e.symm.continuous
    change HasSum (fun j => e.symm (P.band j (e x))) (e.symm (e x)) at h
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  upper j x := by
    change P.size (e (e.symm (P.band j (e x)))) ≤ up j * ‖e.symm (P.band j (e x))‖ₑ
    rw [LinearIsometryEquiv.apply_symm_apply,e.symm.enorm_map]
    exact P.upper j _
  lower j x := by
    change ‖e.symm (P.wide j (e x))‖ₑ ≤ down j * P.size (e x)
    rw [e.symm.enorm_map]
    exact P.lower j _

end Data
end Curvature.Sharp.OffDiagonal
