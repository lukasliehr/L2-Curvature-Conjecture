import Curvature.Analysis.CurveIntegral
import Curvature.Analysis.TimeDerivative

/-!
# Bochner calculus on any subinterval

Part 2, Lemma 7.5 (`st:xb-007:interval-calculus`). A curve is represented
by its values on the closed interval. We take its zero extension for
integration. At both endpoints of a nondegenerate interval we prove
the derivative in the sense of Definition 6.18. For the increment formula
only the derivative in the open interval is needed.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Curvature.Time

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b s t c : ℝ} {w v : ℝ → Y}

theorem interval_integrable (hv : ContinuousOn v (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable ((Icc a b).indicator v) volume s t ∧
    (∫ x in s..t, (Icc a b).indicator v x) = ∫ x in s..t, v x := by
  have he : EqOn ((Icc a b).indicator v) v (uIcc s t) :=
    fun _ hx ↦ indicator_of_mem (uIcc_subset_Icc hs ht hx) v
  exact ⟨((hv.mono (uIcc_subset_Icc hs ht)).congr he).intervalIntegrable,
    intervalIntegral.integral_congr he⟩

theorem interval_same (w v : ℝ → Y) (a b t : ℝ) :
    (∫ x in t..t, (Icc a b).indicator v x) = 0 ∧ w t - w t = 0 := by simp

variable [CompleteSpace Y]

theorem interval_linear [CompleteSpace Z] (L : Y →L[ℝ] Z) (hv : ContinuousOn v (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    L (∫ x in s..t, (Icc a b).indicator v x) =
      ∫ x in s..t, (Icc a b).indicator (L ∘ v) x := by
  rw [← L.intervalIntegral_comp_comm (interval_integrable hv hs ht).1]
  apply intervalIntegral.integral_congr
  intro x hx
  have h := uIcc_subset_Icc hs ht hx
  simp only [indicator_of_mem h, Function.comp_apply]

/-- Every base point in the interval is allowed. -/
theorem interval_primitive (hab : a < b) (hv : ContinuousOn v (Icc a b))
    (hc : c ∈ Icc a b) :
    let P := fun t ↦ ∫ r in c..t, (Icc a b).indicator v r
    ContDiffOn ℝ 1 P (Icc a b) ∧ (∃ u, IsJet (Icc a b) 1 P u) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt P (v t) (Icc a b) t ∧
      derivWithin P (Icc a b) t = v t := by
  intro P
  let V : C(Icc a b, Y) := ⟨(Icc a b).restrict v, continuousOn_iff_continuous_restrict.mp hv⟩
  let q : Icc a b := ⟨c, hc⟩
  let A := CurveIntegral.primitive hab.le q V
  have he (t : ℝ) (ht : t ∈ Icc a b) : P t = CurveIntegral.extend hab.le A t := by
    rw [show CurveIntegral.extend hab.le A t = A ⟨t, ht⟩ from
      CurveIntegral.extend_coe hab.le A ⟨t, ht⟩]
    change (∫ r in c..t, (Icc a b).indicator v r) =
      ∫ r in c..t, CurveIntegral.extend hab.le V r
    rw [(interval_integrable hv hc ht).2]
    exact intervalIntegral.integral_congr fun r hr ↦
      (CurveIntegral.extend_coe hab.le V ⟨r, uIcc_subset_Icc hc ht hr⟩).symm
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt P (v t) (Icc a b) t :=
    (CurveIntegral.primitive_hasDerivWithinAt hab.le q V ⟨t, ht⟩).congr he (he _ ht)
  have hu := uniqueDiffOn_Icc hab
  have hd' := fun t ht ↦ (hd t ht).derivWithin (hu t ht)
  have hs : ContDiffOn ℝ 1 P (Icc a b) := (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht ↦ (hd _ ht).differentiableWithinAt, hv.congr fun t ht ↦ hd' t ht⟩
  exact ⟨hs, (contDiffOn_iff_jet (r := 1) hu).mp hs, fun t ht ↦ ⟨hd t ht, hd' t ht⟩⟩

/-- The order of the endpoints is free, even on a singleton interval. -/
theorem interval_increment (hw : ContinuousOn w (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt w (v x) x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t - w s = ∫ x in s..t, (Icc a b).indicator v x := by
  rw [(interval_integrable hv hs ht).2]
  have step (x y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      (∫ z in x..y, v z) = w y - w x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hw.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
      (hv.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  rcases le_total s t with h | h
  · exact (step s t hs ht h).symm
  · rw [intervalIntegral.integral_symm, step t s ht hs h, neg_sub]

theorem interval_increment_derivWithin (hab : a < b) (hw : ContDiffOn ℝ 1 w (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t - w s = ∫ x in s..t, (Icc a b).indicator (derivWithin w (Icc a b)) x := by
  refine interval_increment hw.continuousOn
    (hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) ?_ hs ht
  intro x hx
  exact ((hw.differentiableOn one_ne_zero) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

end Curvature.Time
