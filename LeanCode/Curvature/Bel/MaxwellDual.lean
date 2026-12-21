import Curvature.Bel.MaxwellDual.Tensor
import Curvature.Bel.ObserverFrame

/-!
# Dual form of the polarized Maxwell stress

Lemma 19.8 (`st:bel:maxwell-dual`). The identities hold as tensors,
so the final component formula can use any ordered basis.
-/

open Module
noncomputable section

namespace Curvature.Bel.Maxwell
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F G : Tensor V 0 2}

theorem dual_identity_tensor (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (h : alternating F) (k : alternating G) :
    tensor L o F G = couple L F G + couple L G F -
      (1/2 * pairing L F G) • ofBilinear L.toLinearMap := by
  obtain ⟨c,_,_,hc,ho⟩ := orient_frame hb o
  have hm (i j : Slot) : form c (ofBilinear L.toLinearMap) i j = WeylArray.lorentz i j := by
    rw [form_apply,ofBilinear_apply,← gram_eq hc]; rfl
  refine form_ext c fun i j => ?_
  have hd := dual_identity (h.skew c) (k.skew c) i j
  rw [form_tensor,couple_frame hc,couple_frame hc,dual_frame hc ho,dual_frame hc ho,
    hd,pairing_frame hc]
  simp only [form,Matrix.of_apply,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  change _ = form c (couple L F G) i j + form c (couple L G F) i j -
    1 / 2 * full (form c F) (form c G) * form c (ofBilinear L.toLinearMap) i j
  rw [couple_frame hc,couple_frame hc,hm]
  unfold form
  ring

theorem tensor_comm (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (h : alternating F) (k : alternating G) :
    tensor L o F G = tensor L o G F := by
  rw [dual_identity_tensor hb o h k,dual_identity_tensor hb o k h,
    pairing_frame hb,pairing_frame hb,full_swap (form b F),add_comm]

theorem tensor_symmetric (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (h : alternating F) (k : alternating G) :
    permute (Equiv.swap (0 : Fin 2) 1) (tensor L o F G) = tensor L o F G := by
  refine form_ext b fun i j => ?_
  have hp (A : Tensor V 0 2) :
      form b (permute (Equiv.swap (0 : Fin 2) 1) A) i j = form b A j i := by
    rw [form,Matrix.of_apply,permute_components,
      show ![i,j] ∘ (Equiv.swap (0 : Fin 2) 1).symm = ![j,i] by funext l; fin_cases l <;> rfl]
    rfl
  rw [hp]
  conv_lhs => rw [tensor_comm hb o h k]
  simp only [form_tensor,couple_frame hb,row_swap _ _ i j]

/-- Maxwell's formula with the free indices in any basis. -/
theorem tensor_components (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (h : alternating F) (k : alternating G)
    (c : Basis Slot ℝ V) (a d : Slot) :
    form c (tensor L o F G) a d =
      form c (couple L F G) a d + form c (couple L G F) a d -
        1/2 * L (c a) (c d) * pairing L F G := by
  rw [dual_identity_tensor hb o h k]
  simp only [form_apply,map_sub,map_add,map_smul,smul_eq_mul,ofBilinear_apply]
  change _ + _ - 1 / 2 * pairing L F G * L (c a) (c d) = _
  ring

end Curvature.Bel.Maxwell
