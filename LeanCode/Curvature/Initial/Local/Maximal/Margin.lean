import Curvature.Initial.Local.Maximal.Basic
import Curvature.Parabolic.Graph.Reduction.Basic

/-!
# Uniform persistence of the slope and speed gaps

Corollary 44.5. Evaluating the first spatial jet in H² gives
continuity in the uniform norm. The H² time derivative of the same
path controls the speed in this norm, even at a closed endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (axis Hs Domain)
open Parabolic.Graph.Reduction (orderSix initialSlope)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {a b t s : ℝ} {g k : Field} {I : Set ℝ}

theorem order_slope (p : Continuation.Path I) (ht : t ∈ I) (y : Plane) :
    initialSlope (orderSix (p.order 6 t)) y = Graph.slope p.height (t,y) := by
  let v := orderSix (p.order 6 t)
  have he : (fun x => p.height (t,x)) = fun x => t + rep v x := by
    funext x
    unfold Continuation.Path.height
    change t + p.remainder (t,x) = _
    unfold v orderSix
    rw [realLower_value (by norm_num)]
    exact congrArg (t + ·) (congrFun (p.remainder_eq (by decide : 2 ≤ 6) ht) x)
  have hv : ContDiff ℝ 1 (rep v) :=
    Hs.realRepresentative_contDiff (k := 1) (by norm_num) v
  apply PiLp.ext
  intro i
  change fderiv ℝ (rep v) y (axis i) = lineDeriv ℝ (fun x => p.height (t,x)) y (axis i)
  rw [he]
  exact ((((hv.differentiable one_ne_zero y).hasFDerivAt.const_add t).hasLineDerivAt
    (axis i)).lineDeriv).symm

private def slopeMap : H ((6:ℕ):ℝ) →L[ℝ] (Plane →ᵇ Domain 3) :=
  (Hs.representativeMap (by norm_num : ((2:ℕ):ℝ)/2 < 2)).comp
    (jetOf (by norm_num : (2:ℝ)+1 ≤ 6) ∘L orderSix)

private def tail (v : Domain 3) : Plane := WithLp.toLp 2 fun i : Fin 2 => v i.succ

private theorem tail_le (v : Domain 3) : ‖tail v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ (n := 2)]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem slope_map (p : Continuation.Path I) (ht : t ∈ I) (y : Plane) :
    Graph.slope p.height (t,y) = tail (slopeMap (p.order 6 t) y) := by
  rw [← order_slope p ht,slopeMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  generalize orderSix (p.order 6 t) = v
  have he (f : Hs.realSpace 2 2 (Domain 3)) :
      Hs.representativeMap (by norm_num) f y = rep f y := rfl
  rw [he]
  apply PiLp.ext
  intro i
  exact ((jetOf_value (by norm_num : (1:ℝ) < 2) (by norm_num : (2:ℝ)+1 ≤ 6)
    v y).2 i).symm

variable (p : Continuation.Path (Icc a b))

private def velocity (t : ℝ) : Plane →ᵇ ℝ :=
  Hs.representativeMap (by norm_num) (derivWithin (p.order 2) (Icc a b) t)

private theorem velocity_map (hab : a < b) (hp : Solves g k p) (ht : t ∈ Icc a b) (y : Plane) :
    rhs g k p.height (t,y) = 1 + velocity p t y := by
  have hd := ((p.smooth 2 a b hab Subset.rfl).differentiableOn (by simp) _ ht)
    |>.hasDerivWithinAt
  have h : HasDerivWithinAt (fun s => p.height (s,y)) (1 + velocity p t y) (Icc a b) t :=
    (hasDerivAt_id' t).hasDerivWithinAt.add
      ((Pointwise.Family.probe y).hasFDerivAt.comp_hasDerivWithinAt t hd)
  exact ((hp t ht y).derivWithin (uniqueDiffOn_Icc hab _ ht)).symm.trans
    (h.derivWithin (uniqueDiffOn_Icc hab _ ht))

theorem uniform (hab : a < b) (hp : Solves g k p) (hs : s ∈ Icc a b)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[Icc a b] s, ∀ y, ‖Graph.slope p.height (t,y) - Graph.slope p.height (s,y)‖ < δ ∧
      |rhs g k p.height (t,y) - rhs g k p.height (s,y)| < δ := by
  have h₁ := (slopeMap.continuous.comp_continuousOn
    (p.smooth 6 a b hab Subset.rfl).continuousOn) s hs
  have h₂ : ContinuousOn (velocity p) (Icc a b) := by
    have hc := p.jet_continuous 2 hab Subset.rfl 1
    rw [iteratedDerivWithin_one] at hc
    exact (Hs.representativeMap (by norm_num : ((2:ℕ):ℝ)/2 < ((2:ℕ):ℝ))).continuous.comp_continuousOn hc
  filter_upwards [self_mem_nhdsWithin, h₁ (ball_mem_nhds _ hd),
    h₂ s hs (ball_mem_nhds _ hd)] with t ht ht₁ ht₂ y
  have H (X : Type) [NormedAddCommGroup X] (f h : Plane →ᵇ X) (hfh : f ∈ ball h δ) :
      ‖f y - h y‖ < δ := by
    rw [mem_ball,dist_eq_norm] at hfh
    exact ((f-h).norm_coe_le_norm y).trans_lt hfh
  constructor
  · rw [slope_map p ht,slope_map p hs]
    exact (tail_le (_ - _)).trans_lt (H _ (slopeMap (p.order 6 t)) (slopeMap (p.order 6 s)) ht₁)
  · rw [velocity_map p hab hp ht,velocity_map p hab hp hs,add_sub_add_left_eq_sub]
    exact H _ (velocity p t) (velocity p s) ht₂

def margin (g k : Field) (p : Continuation.Path (Icc a b)) (P c t : ℝ) :=
  ∀ y, ‖Graph.slope p.height (t,y)‖ ≤ P ∧ c ≤ rhs g k p.height (t,y)

theorem persist (hab : a < b) (hp : Solves g k p) (hs : s ∈ Ico a b)
    {P c : ℝ} (hP : P < ε₀) (hc : 0 < c)
    (hm : s ∈ closure {t | t ∈ Icc a b ∧ margin g k p P c t}) :
    ∃ B, s < B ∧ B ≤ b ∧ ∀ t ∈ Ico s B, ∀ y,
      ‖Graph.slope p.height (t,y)‖ < ε₀ ∧ 0 < rhs g k p.height (t,y) := by
  let δ := min ((ε₀-P)/2) (c/2)
  have hd : 0 < δ := lt_min (half_pos (sub_pos.mpr hP)) (half_pos hc)
  obtain ⟨d,hd',hu⟩ := Metric.mem_nhdsWithin_iff.mp
    (uniform p hab hp (Ico_subset_Icc_self hs) hd)
  obtain ⟨u,⟨hu₁,hu₂⟩,hdu⟩ := Metric.mem_closure_iff.mp hm d hd'
  have hu' := hu (show u ∈ ball s d ∩ Icc a b from ⟨mem_ball.mpr (by rwa [dist_comm]),hu₁⟩)
  refine ⟨min b (s+d),lt_min hs.2 (lt_add_of_pos_right _ hd'),min_le_left _ _,?_⟩
  intro t ht y
  have ht' : t ∈ ball s d ∩ Icc a b := by
    refine ⟨?_,hs.1.trans ht.1,ht.2.le.trans (min_le_left ..)⟩
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2.trans_le (min_le_right b (s+d))]
  obtain ⟨hts,htv⟩ := hu ht' y
  obtain ⟨hus,huv⟩ := hu' y
  obtain ⟨huP,huc⟩ := hu₂ y
  constructor
  · have h₁ := norm_le_norm_sub_add (Graph.slope p.height (t,y)) (Graph.slope p.height (s,y))
    have h₂ := norm_le_norm_sub_add (Graph.slope p.height (s,y)) (Graph.slope p.height (u,y))
    rw [norm_sub_rev] at h₂
    linarith only [h₁,h₂,hts,hus,huP,show δ ≤ (ε₀-P)/2 from min_le_left _ _]
  · linarith only [(abs_lt.mp htv).1,(abs_lt.mp huv).2,huc,show δ ≤ c/2 from min_le_right _ _]

end Curvature.Initial.Local.Maximal
