import Curvature.Parabolic.Graph.Corrections

/-!
# Restriction to the unshifted parameter family

The chosen family retains all integral and Sobolev identities.
Restricting the displacement to zero allows the joint smoothness
and mixed bounds to be read directly in the original coordinates.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family
open Sobolev (Domain Hs axis)
open Energy (μ Times realZero realEquation Square)
open Coefficients (lap trace5 Q path5 lift6 CH)
open SmoothGraph (Curve)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (F : Family d)

theorem at_zero {l : Domain d} (hl : l ∈ F.Λ) : (l,(0 : Plane)) ∈ F.P :=
  ⟨hl,mem_ball_self zero_lt_one⟩

def restrictZero (A : Pointwise.Family F.T_pos F.P) : Pointwise.Family F.T_pos F.Λ where
  open_set := F.isOpen
  V i j l := A.V i j (l,0)
  smooth i j := (A.smooth i j).comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hl => F.at_zero hl
  common i j k h l hl := A.common i j k h (l,0) (F.at_zero hl)
  deriv i j l hl := A.deriv i j (l,0) (F.at_zero hl)

def lifted (l : Domain d) := F.pathAt F.T_pos (l,0) (F.correction (l,0))

private theorem start_path {T : ℝ} {hT : 0 < T} (w : Energy.realZero hT 4 2) :
    path5 (hT := hT) w (Energy.start hT) = 0 :=
  (Coefficients.path5_apply w (Energy.start hT)).trans
    ((congrArg (realLower (by norm_num : (5:ℝ) ≤ 4+1) 2 ℝ) (show
      Energy.path w.val (Energy.start hT) = 0 from w.property)).trans (map_zero _))

theorem lifted_apply (l : Domain d) (t : Times F.T) :
    F.lifted l t = trace5 (F.trace (l,0)) + path5 (hT := F.T_pos) (F.correction (l,0)) t := rfl

theorem lifted_start (l : Domain d) :
    F.lifted l (Energy.start F.T_pos) = trace5 (orderSix (F.v 6 l)) :=
  (F.lifted_apply l _).trans ((congrArg₂ (· + ·) (congrArg trace5 (F.trace_zero l))
    (start_path (F.correction (l,0)))).trans (add_zero _))

theorem realization :
    ∃ R : Pointwise.Family F.T_pos F.Λ, ∀ l ∈ F.Λ, ∀ t : Times F.T,
      (∀ y, R.value (l,t.val,y) = rep (F.lifted l t) y) ∧
      ∀ y, R.timeValue 1 (l,t.val,y) =
        rep (Primitive.formula F.subst (SmoothGraph.arguments F.U (l,0) t)) y := by
  have hs := Primitive.formula_smooth (Λ := F.Λ) F.subst_smooth
  obtain ⟨A,_,ha,hb⟩ := SmoothGraph.all_orders F.primitive F.isOpen F.U_smooth F.translated hs
  refine ⟨F.restrictZero A,fun l hl t => ⟨?_,?_⟩⟩
  · intro y
    exact (ha _ (F.at_zero hl) t y).trans (congrFun (F.U_value (l,0) t) y)
  · intro y
    refine (hb _ (F.at_zero hl) t y).trans ?_
    rw [SmoothGraph.rhs,SmoothGraph.lift_apply hs.continuousOn
      (u := SmoothGraph.arguments F.U (l,0)) (fun _ => ⟨F.at_zero hl,mem_univ _⟩)]

def result := F.realization.choose

theorem value {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) :
    F.result.value (l,t.val,y) = rep (F.lifted l t) y :=
  (F.realization.choose_spec l hl t).1 y

theorem rate {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) :
    F.result.timeValue 1 (l,t.val,y) =
      rep (Primitive.formula F.subst (SmoothGraph.arguments F.U (l,0) t)) y :=
  (F.realization.choose_spec l hl t).2 y

def height (l : Domain d) (w : Label) := F.c + w.1 + F.result.value (l,w)

theorem initial {l : Domain d} (hl : l ∈ F.Λ) (y : Plane) :
    F.height l (0,y) = F.c + rep (F.v 6 l) y := by
  change F.c + 0 + F.result.value (l,(Energy.start F.T_pos).val,y) = _
  rw [F.value hl,F.lifted_start,trace5,orderSix,
    realLower_value (by norm_num),realLower_value (by norm_num),add_zero]

theorem height_smooth {l : Domain d} (hl : l ∈ F.Λ) :
    ContDiffOn ℝ ∞ (F.height l) (strip (Icc 0 F.T)) :=
  (contDiffOn_const.add contDiffOn_fst).add
    (F.result.joint.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨hl,hz⟩)

theorem slice {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) :
    (fun y => F.height l (t.val,y)) = fun y => F.c + t.val + rep (F.lifted l t) y := by
  funext y
  rw [height,F.value hl]

theorem spatial_value {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) (i : Fin 2) :
    spatial i (F.height l) (t.val,y) = fderiv ℝ (rep (F.lifted l t)) y (axis i) := by
  change lineDeriv ℝ (fun x => F.height l (t.val,x)) y (axis i) = _
  have hd := Hs.realRepresentative_contDiff (k := 1) (by norm_num) (F.lifted l t)
  rw [F.slice hl t]
  have hh := (hd.differentiable (by simp) y).hasFDerivAt.const_add (F.c+t.val)
  exact (hh.hasLineDerivAt (axis i)).lineDeriv

theorem hessian_value {l : Domain d} (hl : l ∈ F.Λ) (t : Times F.T) (y : Plane) (i j : Fin 2) :
    hessian (F.height l) (t.val,y) i j =
      fderiv ℝ (fderiv ℝ (rep (F.lifted l t))) y (axis i) (axis j) := by
  let u := rep (F.lifted l t)
  have hc : ContDiff ℝ 2 u := by
    simpa only [u,Nat.cast_ofNat] using Hs.realRepresentative_contDiff (k := 2) (by norm_num) (F.lifted l t)
  have hd : ContDiff ℝ 1 (fun x => fderiv ℝ u x (axis j)) :=
    (hc.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const
  change lineDeriv ℝ (fun x => spatial j (F.height l) (t.val,x)) y (axis i) = _
  rw [funext (fun x => F.spatial_value hl t x j)]
  exact (hd.differentiable one_ne_zero y).lineDeriv_eq_fderiv.trans
    (GeometryBackground.mixed_second hc.contDiffAt (axis i) (axis j)).1

end Curvature.Parabolic.Graph.Reduction.Family
