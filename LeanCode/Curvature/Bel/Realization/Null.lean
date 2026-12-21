import Curvature.Bel.Realization.Transverse
import Curvature.Bel.OpenData.Actions

/-!
# Selected face overlaps are null in both orders

For Lemma 19.42 (`st:fd021-1:realization`). These properties in fact
hold for every open realization. The vectors used to test regularity
are a spatial axis and the null generator with clock derivative one.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

theorem top_light_null (o : c.Opt) :
    A.data.σ c.top (A.data.face c.top ∩ A.data.face (c.light o)) = 0 := by
  apply A.data.transverse_null c.top (c.light o) _
    ((A.data.compact_face _).measurableSet.inter (A.data.compact_face _).measurableSet)
    (fun _ hx => ⟨hx.1.2,hx.2.2⟩)
  intro q hq
  obtain ⟨i,hi⟩ := o.val.1.axis_nonzero (A.face_O hq.2)
  exact ⟨(0,Sobolev.axis i),by rw [A.derivative_top hq.1,neg_zero],
    by rw [A.derivative_light o hq.2]; exact hi⟩

theorem light_time_tangent (o : c.Opt) (hp : p ∈ A.data.face (c.light o)) :
    ∃ v, fderiv ℝ (A.data.f (c.light o)) p v = 0 ∧ v.1 = 1 := by
  have h := A.face_O hp
  refine ⟨R.n p • o.val.1.L p,?_,o.val.1.time h⟩
  rw [A.derivative_light o hp, o.val.1.differential _ h, map_smul,
    o.val.1.null _ h, smul_zero, mul_zero]

theorem light_top_null (o : c.Opt) :
    A.data.σ (c.light o) (A.data.face (c.light o) ∩ A.data.face c.top) = 0 := by
  apply A.data.transverse_null (c.light o) c.top _
    ((A.data.compact_face _).measurableSet.inter (A.data.compact_face _).measurableSet)
    (fun _ hx => ⟨hx.1.2,hx.2.2⟩)
  intro q hq
  obtain ⟨v,hv,ht⟩ := A.light_time_tangent o hq.1
  exact ⟨v,hv,by rw [A.derivative_top hq.2,ht]; norm_num⟩

theorem light_leaf_null (o : c.Opt) (s : ℝ) :
    A.data.σ (c.light o) (A.data.face (c.light o) ∩ R.leaf s) = 0 := by
  have he : A.data.face (c.light o) ∩ R.leaf s =
      A.data.face (c.light o) ∩ {p | p.1 = s} := by
    ext x
    exact and_congr_right (fun hx => and_iff_right (A.face_O hx))
  rw [he]
  refine A.data.transverse_function_null (c.light o) _
    ((A.data.compact_face _).measurableSet.inter
      (isClosed_eq continuous_fst continuous_const).measurableSet)
    (f := fun q => q.1 - s) isOpen_univ (contDiffOn_fst.sub contDiffOn_const)
    (fun _ hx => ⟨mem_univ _,sub_eq_zero.mpr hx.2⟩) ?_
  intro q hq
  obtain ⟨v,hv,ht⟩ := A.light_time_tangent o hq.1
  have h : HasFDerivAt (fun q : ChartPoint => q.1 - s)
      (ContinuousLinearMap.fst ℝ ℝ ChartSpace) q := hasFDerivAt_fst.sub_const s
  exact ⟨v,hv,((DFunLike.congr_fun h.fderiv v).trans ht).trans_ne one_ne_zero⟩

theorem light_cap_null (o : c.Opt) :
    A.data.σ (c.light o) (A.data.face (c.light o) ∩ R.leaf R.final) = 0 :=
  A.light_leaf_null o R.final

theorem null_overlaps : A.NullOverlaps := by
  intro i hi j hj hne
  rw [A.selected,c.mem_selected] at hi hj
  rcases hi with rfl|⟨o,rfl⟩ <;> rcases hj with rfl|⟨v,rfl⟩
  · exact (hne rfl).elim
  · exact A.top_light_null v
  · exact A.light_top_null o
  · exact (hne (congrArg c.light (Subsingleton.elim o v))).elim

end OpenData
end Curvature.Bel
