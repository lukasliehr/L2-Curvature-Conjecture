import Curvature.Initial.MeasurableScale.Basic
import Curvature.Weighted.WeakCalculus.Partial

/-!
# L² slices and their weak partials

For `st:fm061-1:measurable-scale`, apply the pointwise mean
value estimate to each mixed jet. Its next time derivative has
the same spatial majorant. This gives a Lipschitz bound in L²
for every spatial derivative without interchanging derivative
orders or taking any difference-quotient limit under an integral.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label Plane)
open Parabolic.Continuation (spatialPartial)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open Sobolev (L2Class MultiIndex indices coordinateDirections HasWeakPartial HasWeakDeriv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data
variable {r s t : ℝ} {p : Label → E}

def sliceClass (h : Data r p) (l : Word) (t : ℝ) : L2Class 2 E :=
  if ht : t ∈ times r then (h.slice_mem l ht).toLp _ else 0

variable (h : Data r p)

theorem sliceClass_ae (l : Word) (ht : t ∈ times r) :
    ⇑(h.sliceClass l t) =ᵐ[volume] fun y => jet r p l (t,y) := by
  rw [sliceClass,dif_pos ht]
  exact (h.slice_mem l ht).coeFn_toLp

theorem slice_lipschitz (l : Word) :
    ∃ B : ℝ, ∀ t ∈ times r, ∀ s ∈ times r,
      ‖h.sliceClass l t - h.sliceClass l s‖ ≤ B * ‖t-s‖ := by
  obtain ⟨A,_,hb⟩ := h.decay (none :: l)
  let v : L2Class 2 ℝ := majorant.toLp _
  refine ⟨A * ‖v‖,fun t ht s hs => ?_⟩
  have he (y : Plane) :
      ‖jet r p l (t,y) - jet r p l (s,y)‖ ≤ A * power (-2) y * ‖t-s‖ :=
    (convex_Icc (-2:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u => jet r p (none :: l) (u,y))
      (fun _ hu => h.slice_time l hu y) (fun u hu => hb (u,y) ⟨hu,trivial⟩) hs ht
  rw [mul_right_comm A]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (h.sliceClass l t) (h.sliceClass l s),
    h.sliceClass_ae l ht,h.sliceClass_ae l hs,majorant.coeFn_toLp] with y ha ht' hs' hv
  change v y = power (-2) y at hv
  rw [ha,Pi.sub_apply,ht',hs',hv,Real.norm_of_nonneg (power_pos _ _).le,mul_right_comm A]
  exact he y

theorem weak (l : Word) (ht : t ∈ times r) (α : MultiIndex 2) :
    HasWeakPartial ⊤ α (h.sliceClass l t) (h.sliceClass (spatial α l) t) := by
  have hc := (h.slice_smooth l ht).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl (∑ i, α i))
  have hd : HasWeakDeriv volume ⊤ (coordinateDirections α) (fun y => jet r p l (t,y))
      (spatialPartial α (fun y => jet r p l (t,y))) :=
    (Sobolev.classical_weak (U := ⊤) hc.contDiffOn α le_rfl).1
  rw [h.slice_partial l ht] at hd
  exact hd.congr (ae_restrict_of_ae (h.sliceClass_ae l ht).symm)
    (ae_restrict_of_ae (h.sliceClass_ae _ ht).symm)

theorem weak_difference (l : Word) (ht : t ∈ times r) (hs : s ∈ times r)
    (α : MultiIndex 2) :
    HasWeakPartial ⊤ α (h.sliceClass l t - h.sliceClass l s : L2Class 2 E)
      (h.sliceClass (spatial α l) t - h.sliceClass (spatial α l) s : L2Class 2 E) := by
  have he := HasWeakDeriv.add (h.weak l ht α) (HasWeakDeriv.smul (h.weak l hs α) (-1))
  simp only [neg_one_smul,← sub_eq_add_neg] at he
  exact he.congr (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm)
    (ae_restrict_of_ae (Lp.coeFn_sub _ _).symm)

end Data
end Curvature.Initial.MeasurableScale
