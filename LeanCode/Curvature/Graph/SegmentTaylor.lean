import Curvature.Calculus.Interval

/-!
# Taylor's formula with continuous endpoint derivatives

Lemma `st:xb-030:segment-taylor`. No two-sided derivative of the
chosen ambient representatives is used at either endpoint.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {q v w : ℝ → E}

theorem segment_increment (hab : a ≤ b) (hq : ContinuousOn q (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt q (v t) t) (hv : IntervalIntegrable v volume a b) :
    q b - q a = ∫ t in a..b, v t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hq hd hv).symm

theorem segment_taylor (hq : ContinuousOn q (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hw : ContinuousOn w (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, HasDerivAt q (v t) t)
    (hd' : ∀ t ∈ Ioo 0 1, HasDerivAt v (w t) t) :
    q 1 - q 0 - v 0 = ∫ t in (0:ℝ)..1, (1-t) • w t := by
  let j := fun t => (1-t) • v t
  have hc : ContinuousOn j (Icc 0 1) := (continuousOn_const.sub continuousOn_id).smul hv
  have hj (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt j ((1-t) • w t - v t) t := by
    simpa only [j,neg_one_smul,sub_eq_add_neg] using!
      (((hasDerivAt_id' t).const_sub 1).smul (hd' t ht))
  have hi : IntervalIntegrable v volume 0 1 := hv.intervalIntegrable_of_Icc zero_le_one
  have hi' : IntervalIntegrable (fun t => (1-t) • w t) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).smul hw).intervalIntegrable_of_Icc zero_le_one
  have he := segment_increment zero_le_one hc hj (hi'.sub hi)
  rw [intervalIntegral.integral_sub hi' hi,← segment_increment zero_le_one hq hd hi] at he
  simp only [j,sub_self,sub_zero,zero_smul,one_smul,zero_sub] at he
  rw [sub_eq_iff_eq_add.mp he.symm]
  abel

end Curvature.Graph
