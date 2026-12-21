import Curvature.Sharp.Setting.Membership
import Curvature.Sobolev.IntegralPlancherel

/-!
# Independence of the L¹ + L² decomposition

The two inclusions in Definition 23.1 agree on the intersection.
Any change of splitting is therefore invisible in the common
negative Sobolev space.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f f' : L1Class E} {g g' : L2Class 2 E}

theorem l1_eq_l2 (he : ⇑f =ᵐ[volume] g) : l1 E f = l2 E g := by
  apply Hs.frequency_ext
  refine (frequency_l1 f).trans (EventuallyEq.trans ?_ (frequency_l2 g).symm)
  have hi := (L1.integrable_coeFn f).congr he
  exact (EventuallyEq.of_eq (funext (Real.fourier_congr_ae he))).trans
    (Sobolev.fourier_class_eq_ae g hi).symm

theorem independent (he : (⇑f + ⇑g) =ᵐ[volume] (⇑f' + ⇑g')) :
    l1 E f + l2 E g = l1 E f' + l2 E g' := by
  have hh : ⇑(f - f') =ᵐ[volume] (g' - g : L2Class 2 E) := by
    filter_upwards [Lp.coeFn_sub f f',Lp.coeFn_sub g' g,he] with x hf hg hx
    rw [hf,hg,Pi.sub_apply,Pi.sub_apply]
    rw [Pi.add_apply,Pi.add_apply] at hx
    exact sub_eq_sub_iff_add_eq_add.mpr (hx.trans (add_comm _ _))
  have hi := l1_eq_l2 hh
  rw [map_sub,map_sub] at hi
  exact (sub_eq_sub_iff_add_eq_add.mp hi).trans (add_comm _ _)

end Curvature.Sharp
