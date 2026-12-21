import Curvature.Initial.ProductTrace.Order

/-!
# Traces on the product strip

Lemma 48.1, `st:initial-dyadic:trace`. The finite-dimensional Hilbert
target includes scalar fields and arrays with the square-sum norm.
C¹ suffices. The estimate needs only the lower bound on the length,
and the same numerical constant works on both scalar fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Hs)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℝ × X → E}

private theorem uniform {H : Type*} [NormedAddCommGroup H] (z : C(Icc a b,H))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t, ‖z t‖^2 ≤ 2 * (A^2 + B^2)) : ‖z‖ ≤ √2 * (A+B) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [h t,mul_nonneg hA hB]

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal
local instance complete : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem complex (hab : 1 ≤ b-a) (hc : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ))
    (hf : MemLp f 2 (slab a b)) (hd : MemLp (diff f) 2 (slab a b)) :
    ∃ z : C(Icc a b,Hs (1/2) 2 E),
      (∀ t : Icc a b, ⇑(Hs.physical (by norm_num) (z t)) =ᵐ[volume] fun y => f (t,y)) ∧
      ‖z‖ ≤ √2 * ((eLpNorm f 2 (slab a b)).toReal + (eLpNorm (diff f) 2 (slab a b)).toReal) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨v,w,q,h,hv,hq⟩ := fields (by linarith : a < b) hc hf hd
  obtain ⟨u,hu,hu'⟩ := (complex_energy h).trace hab
  let z : C(Icc a b,Hs (1/2) 2 E) := ⟨_,hu.restrict⟩
  refine ⟨z,fun t => ?_,uniform z ENNReal.toReal_nonneg ENNReal.toReal_nonneg fun t => ?_⟩
  · change ⇑(Hs.physical (by norm_num) (u t)) =ᵐ[volume] _
    rw [(hu' t t.property).1]
    exact hv t t.property
  · rw [← hq]
    exact (hu' t t.property).2

end Complex

theorem real [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hab : 1 ≤ b-a)
    (hc : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ))
    (hf : MemLp f 2 (slab a b)) (hd : MemLp (diff f) 2 (slab a b)) :
    ∃ z : C(Icc a b,Hs.realSpace (1/2) 2 E),
      (∀ t : Icc a b, ⇑(Hs.realPhysical (by norm_num) (z t)) =ᵐ[volume] fun y => f (t,y)) ∧
      ‖z‖ ≤ √2 * ((eLpNorm f 2 (slab a b)).toReal + (eLpNorm (diff f) 2 (slab a b)).toReal) := by
  obtain ⟨v,w,q,h,hv,hq⟩ := fields (by linarith : a < b) hc hf hd
  obtain ⟨z,hz⟩ := real_trace h hab
  refine ⟨z,fun t => ?_,uniform z ENNReal.toReal_nonneg ENNReal.toReal_nonneg fun t => ?_⟩
  · rw [(hz t).1]
    exact hv t t.property
  · rw [← hq]
    exact (hz t).2

end Curvature.Initial.ProductTrace
