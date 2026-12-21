import Curvature.Sharp.Sobolev.Reality

/-!
# Sobolev embeddings and homogeneous interpolation on the plane

Theorem `st:sharp:sobolev`. The real and complex positive-order
bounds are `embedding`, `order_one`, `homogeneous`, `four_sq` and
their real versions. The negative-order maps below and in
`Sobolev.Negative` preserve the distributional action. Lowering
the order to −1 at the dual fourth exponent preserves this action.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


open Curvature.Sobolev.Complexified (embed memLp_embed_iff)
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable [Fact (1 ≤ ENNReal.ofReal (q s))]

private def complexInput : DualInput s E →L[ℝ] DualInput s (Complexified E) :=
  embed.toContinuousLinearMap.compLpL _ volume

private theorem complexInput_ae (h : DualInput s E) :
    (⇑(complexInput h)) =ᵐ[volume] (fun x => embed (h x)) :=
  embed.toContinuousLinearMap.coeFn_compLpL h

private theorem inclusion_complexInput (hs : s ∈ Ioo (0:ℝ) 1) (h : DualInput s E) :
    inclusion hs (complexInput h) = (negativeReal hs (Lp.memLp h)).val := by
  apply action_ext
  intro φ
  rw [inclusion_action,negativeReal_action]
  exact integral_congr_ae ((complexInput_ae h).mono fun _ he => congrArg (_ • ·) he)

def realInclusion (hs : s ∈ Ioo (0:ℝ) 1) :
    DualInput s E →L[ℝ] Hs.realSpace (-s) 2 E :=
  (((inclusion (E := Complexified E) hs).restrictScalars ℝ).comp complexInput).codRestrict
    (Hs.realSpace (-s) 2 E) fun h => by
      change inclusion hs (complexInput h) ∈ _
      rw [inclusion_complexInput]
      exact Subtype.property _

theorem realInclusion_apply (hs : s ∈ Ioo (0:ℝ) 1) (h : DualInput s E) :
    realInclusion hs h = negativeReal hs (Lp.memLp h) :=
  Subtype.ext (inclusion_complexInput hs h)

theorem realInclusion_action (hs : s ∈ Ioo (0:ℝ) 1) (h : DualInput s E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-s) (realInclusion hs h).val φ = ∫ x, φ x • embed (h x) := by
  rw [realInclusion_apply,negativeReal_action]

theorem realInclusion_injective (hs : s ∈ Ioo (0:ℝ) 1) :
    Function.Injective (realInclusion (E := E) hs) := by
  intro h k he
  rw [realInclusion_apply,realInclusion_apply] at he
  have hh := negative_injective hs (memLp_embed_iff.mpr (Lp.memLp h))
    (memLp_embed_iff.mpr (Lp.memLp k)) (congrArg Subtype.val he)
  exact Lp.ext (hh.mono fun _ hx => embed.injective hx)

theorem realInclusion_bound (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖realInclusion (E := E) hs‖ ≤ C s := by
  refine ContinuousLinearMap.opNorm_le_bound _ (C_pos hs).le fun h => ?_
  rw [realInclusion_apply,Lp.norm_def]
  exact negativeReal_norm hs (Lp.memLp h)

end

theorem real_dual_four {h : X → E} (hh : MemLp h (4/3)) :
    ∃ u : Hs.realSpace (-(1/2)) 2 E,
      (∀ φ : 𝓢(X,ℂ), Hs.action _ u.val φ = ∫ x, φ x • embed (h x)) ∧
      ‖u‖ ≤ C (1/2) * (eLpNorm h (4/3) volume).toReal ∧
      ∃ v : Hs.realSpace (-1) 2 E, ‖v‖ ≤ ‖u‖ ∧ Hs.action _ v.val = Hs.action _ u.val := by
  have he : ENNReal.ofReal (q (1/2)) = 4/3 := by
    rw [dual_four_exponent,ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hm : MemLp h (ENNReal.ofReal (q (1/2))) := he.symm ▸ hh
  let u := negativeReal half_range hm
  have ha : (-1:ℝ) ≤ -(1/2) := by norm_num
  let v : Hs.realSpace (-1) 2 E := ⟨Hs.lower ha u.val,Hs.lower_mem_realSpace ha u.property⟩
  refine ⟨u,negativeReal_action half_range hm,?_,v,Hs.norm_lower_le ha u.val,
    Hs.action_lower ha u.val⟩
  rw [← he]
  exact negativeReal_norm half_range hm

end Curvature.Sharp.PlaneSobolev
