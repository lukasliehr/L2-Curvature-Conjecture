import Curvature.ScalarRegion.ClosedCuts.Domain
import Curvature.Bel.Realization.Transverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularity and selected intersections

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). The graph and top
can coincide on sets of positive measure, including an entire cap.
The only selected pair is the top and the optional optical level.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.Cut
open Bel

variable {R : CutData} (c : Cut R) {p : ChartPoint}

theorem derivative_graph (hp : p ∈ c.U) :
    fderiv ℝ (c.f c.graph) p = graphRow (fderiv ℝ R.h p.2) := by
  have hh := (R.smoothh.contDiffAt (isOpen_ball.mem_nhds hp.1.1)).differentiableAt (by simp)
  exact (hasFDerivAt_fst.sub (hh.hasFDerivAt.comp p (f := Prod.snd) hasFDerivAt_snd)).fderiv

theorem derivative_top (p Y : ChartPoint) :
    fderiv ℝ (c.f c.top) p Y = -Y.1 := by
  have h : HasFDerivAt (fun q : ChartPoint => c.b - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ChartSpace) p := hasFDerivAt_fst.const_sub c.b
  exact DFunLike.congr_fun h.fderiv Y

theorem derivative_side (p Y : ChartPoint) :
    fderiv ℝ (c.f c.side) p Y = -2 * (R.r p.1 * (R.speed * Y.1) + ⟪p.2,Y.2⟫) := by
  have ht : HasFDerivAt (@Prod.fst ℝ ChartSpace) (ContinuousLinearMap.fst ℝ ℝ ChartSpace) p :=
    hasFDerivAt_fst
  have hx : HasFDerivAt (@Prod.snd ℝ ChartSpace) (ContinuousLinearMap.snd ℝ ℝ ChartSpace) p :=
    hasFDerivAt_snd
  have hr := ((ht.sub_const R.start).const_smul R.speed).const_sub R.radius
  refine (DFunLike.congr_fun ((hr.pow 2).sub hx.norm_sq).fderiv Y).trans ?_
  simp only [sub_apply, neg_apply, smul_apply, two_smul, add_apply, show 2 - 1 = (1:ℕ) by decide, pow_one]
  change (R.r p.1 + R.r p.1) * -(R.speed * Y.1) - (⟪p.2,Y.2⟫ + ⟪p.2,Y.2⟫) = _
  ring

theorem derivative_light (o : c.Opt) (hp : p ∈ c.D) :
    fderiv ℝ (c.f (c.light o)) p = fderivWithin ℝ o.val.phase.u
      (R.optics o.val.W o.val.openW o.val.sub).O p :=
  (o.val.phase.defining_deriv _ (o.val.phase.subset (o.val.mem hp.1))).trans
    (o.val.phase.extension_deriv (o.val.mem hp.1))

theorem regular (i : c.Index) (hp : p ∈ c.U) (h : c.f i p = 0) : fderiv ℝ (c.f i) p ≠ 0 := by
  revert h
  refine c.cases (P := fun i => c.f i p = 0 → fderiv ℝ (c.f i) p ≠ 0)
    ?_ ?_ ?_ (fun o => ?_) i
  · intro _ he
    have H := DFunLike.congr_fun ((c.derivative_graph hp).symm.trans he) timeAxis
    simp [graphRow_apply,timeAxis] at H
  · intro _ he
    have H := c.derivative_top p timeAxis
    rw [he,zero_apply] at H
    exact (neg_ne_zero.mpr one_ne_zero) H.symm
  · intro _ he
    have H := c.derivative_side p timeAxis
    rw [he,zero_apply] at H
    have hr : 0 < R.r p.1 := hp.1.2
    simp [hr.ne',R.positive.ne'] at H
  · exact (o.val.phase.ambient o.val.v).regular _ (mem_iInter.mp hp.2 o)

def data : Cuts.Data c.Index where
  U := c.U
  S := c.selected
  f := c.f
  W := fun _ => c.U
  openU := c.openU
  continuous := fun i => (c.smooth i).continuousOn
  openW := fun _ => c.openU
  sub := fun _ => Subset.rfl
  nonpos := fun _ _ h _ => h
  smooth := c.smooth
  regular := fun i _ => c.regular i
  compact := c.cut_eq.symm ▸ c.compact

theorem data_D : c.data.D = c.D := c.cut_eq
theorem face_D {i} (hp : p ∈ c.data.face i) : p ∈ c.D := c.data_D.le hp.1
theorem face_O {i} (hp : p ∈ c.data.face i) : p ∈ R.O := c.subset_O (c.face_D hp)

theorem face_light (o : c.Opt) : c.data.face (c.light o) = c.D ∩ o.val.level := by
  ext p
  rw [Cuts.Data.face,c.data_D,mem_inter_iff,mem_inter_iff]
  refine and_congr_right (fun hp => ?_)
  have hm := o.val.mem hp.1
  change p ∈ c.U ∧ o.val.phase.extension p - o.val.v = 0 ↔
    p ∈ (R.optics o.val.W o.val.openW o.val.sub).O ∧ o.val.phase.u p = o.val.v
  rw [and_iff_right (c.contains hp.1),and_iff_right hm,o.val.phase.extension_eq hm,sub_eq_zero]

theorem top_light_null (o : c.Opt) :
    c.data.σ c.top (c.data.face c.top ∩ c.data.face (c.light o)) = 0 := by
  apply c.data.transverse_null c.top (c.light o) _
    ((c.data.compact_face _).measurableSet.inter (c.data.compact_face _).measurableSet)
    (fun _ hx => ⟨hx.1.2,hx.2.2⟩)
  intro q hq
  have hd := c.face_D hq.1
  obtain ⟨i,hi⟩ := o.val.phase.axis_nonzero (o.val.mem hd.1)
  exact ⟨(0,Sobolev.axis i),(c.derivative_top _ _).trans neg_zero,
    (DFunLike.congr_fun (c.derivative_light o hd) _).trans_ne hi⟩

theorem light_top_null (o : c.Opt) :
    c.data.σ (c.light o) (c.data.face (c.light o) ∩ c.data.face c.top) = 0 := by
  apply c.data.transverse_null (c.light o) c.top _
    ((c.data.compact_face _).measurableSet.inter (c.data.compact_face _).measurableSet)
    (fun _ hx => ⟨hx.1.2,hx.2.2⟩)
  intro q hq
  have hd := c.face_D hq.1
  have hm := o.val.mem hd.1
  refine ⟨R.n q • o.val.phase.L q,?_,(c.derivative_top _ _).trans_ne
    (neg_ne_zero.mpr ((o.val.phase.time hm).trans_ne one_ne_zero))⟩
  refine (DFunLike.congr_fun (c.derivative_light o hd) _).trans ?_
  rw [o.val.phase.differential _ hm,map_smul,o.val.phase.null _ hm,smul_zero,mul_zero]

theorem null_overlaps :
    ∀ i ∈ c.data.S, ∀ j ∈ c.data.S, i ≠ j → c.data.σ i (c.data.face i ∩ c.data.face j) = 0 := by
  intro i hi j hj hne
  rcases hi with rfl|⟨o,rfl⟩ <;> rcases hj with rfl|⟨v,rfl⟩
  · exact (hne rfl).elim
  · exact c.top_light_null v
  · exact c.light_top_null o
  · exact (hne (congrArg c.light (Subsingleton.elim o v))).elim

end Curvature.ScalarRegion.Cut
