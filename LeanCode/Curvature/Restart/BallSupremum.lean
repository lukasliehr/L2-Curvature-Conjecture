import Curvature.Restart.BallSupremum.Cartesian

/-!
# A continuous representative on each open ball

Part 20, `st:xb-205:ball-supremum`. Both estimates use the standard
ball extension, so the constants only involve the radius. Uniqueness
is asserted on the ball, independently of any choice off the ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Restart.BallSupremum

open Extension.Ball.Density (CartesianData OrderedData Hessian)
open Weighted (X Region MemSobolev unweightedNorm vol)
open Sobolev.Ball (region Q)

def orderedConstant (R : ℝ) :=
  (Sobolev.embeddingConstant 3 2).toReal * Real.sqrt 6 * Sobolev.Ball.χ.M₂ R 2

def constant (R : ℝ) :=
  (Sobolev.embeddingConstant 3 2).toReal * Real.sqrt 12 * Sobolev.Ball.χ.M₂ R 2

theorem factor (R : ℝ) : constant R = orderedConstant R * Real.sqrt 2 := by
  rw [constant,orderedConstant,show (12:ℝ) = 6*2 by norm_num,Real.sqrt_mul (by norm_num)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Region} {f : X → E} {c x : X} {R : ℝ}

theorem orderedConstant_nonneg (hr : 0 < R) : 0 ≤ orderedConstant R := by
  rw [orderedConstant,mul_assoc]
  exact mul_nonneg ENNReal.toReal_nonneg (Sobolev.Ball.A_pos hr).le

theorem constant_nonneg (hr : 0 < R) : 0 ≤ constant R := by
  rw [factor]
  exact mul_nonneg (orderedConstant_nonneg hr) (Real.sqrt_nonneg _)

/-- The first bound is for the ordered weak gradient and Hessian. The
second uses the full H² norm, with each multi-index counted once. -/
theorem ball_supremum (hr : 0 < R) (hf : MemSobolev (region c R) 2 f) :
    ∃ (G : X → Sobolev.Gradient 3 E) (T : X → Hessian 3 E) (v : X → E),
      OrderedData (region c R) 2 2 f G T ∧
      ContinuousOn v (ball c R) ∧ v =ᵐ[volume.restrict (ball c R)] f ∧
      (∀ w : X → E, ContinuousOn w (ball c R) → w =ᵐ[volume.restrict (ball c R)] f →
        EqOn w v (ball c R)) ∧
      (⨆ y : ball c R, ‖v y.val‖) ≤ orderedConstant R * Q (region c R) 2 f G T ∧
      orderedConstant R * Q (region c R) 2 f G T ≤
        constant R * (unweightedNorm (region c R) 2 f).toReal := by
  have hc := cartesian hf
  obtain ⟨G,T,h⟩ := hc.ordered
  obtain ⟨v,hv,he,hb⟩ := Sobolev.Ball.continuous_representative hr h
  refine ⟨G,T,v,h,hv.continuousOn,he,fun w hw hw' =>
    Measure.eqOn_open_of_ae_eq (hw'.trans he.symm) isOpen_ball hw hv.continuousOn,?_,?_⟩
  · letI : Nonempty (ball c R) := ⟨⟨c,mem_ball_self hr⟩⟩
    rw [orderedConstant,mul_assoc (Sobolev.embeddingConstant 3 2).toReal]
    exact ciSup_le fun y => hb y.val
  · rw [factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Q_le hc h) (orderedConstant_nonneg hr)

/-- Point evaluation of any continuous member, including restrictions of
a single field to balls with different centers. -/
theorem pointwise (hr : 0 < R) (hf : MemSobolev Ω 2 f) (hc : ContinuousOn f Ω)
    (hB : ball c R ⊆ Ω) (hx : x ∈ ball c R) :
    ‖f x‖ ≤ constant R * (unweightedNorm Ω 2 f).toReal := by
  obtain ⟨hm,hU⟩ := restrict hf (V := region c R) hB
  have h := cartesian hm
  obtain ⟨G,T,ho⟩ := h.ordered
  obtain ⟨v,hv,he,hb⟩ := Sobolev.Ball.continuous_representative hr ho
  have heq : v x = f x :=
    Measure.eqOn_open_of_ae_eq he isOpen_ball hv.continuousOn (hc.mono hB) hx
  rw [← heq,factor,mul_assoc]
  refine (hb x).trans ?_
  rw [← show orderedConstant R = (Sobolev.embeddingConstant 3 2).toReal * Sobolev.Ball.A R from by rw [orderedConstant,mul_assoc]; rfl]
  exact mul_le_mul_of_nonneg_left ((Q_le h ho).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hf.2.ne hU) (Real.sqrt_nonneg _))) (orderedConstant_nonneg hr)

end Curvature.Restart.BallSupremum
