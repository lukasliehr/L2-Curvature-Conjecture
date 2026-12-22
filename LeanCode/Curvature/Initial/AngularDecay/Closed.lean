import Curvature.Initial.AngularDecay.Fields

/-!
# Decay on both end leaves

Extend each jet bound by continuity from the open strip. The
constant over the remaining bounded part of the cylinder comes
from compactness, independently for each weight and word.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open MeasurableScale (Word jet direction)
open Parabolic.Continuation.Weight (bracket)

omit [NormedSpace ℝ V] in
private theorem full {f : Label → V} (hf : ContinuousOn f (box 2)) {m : ℕ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ Tail (fun z => ‖f z‖ ≤ C * power (-(m:ℝ)) z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ box 2, ‖f z‖ ≤ C * power (-(m:ℝ)) z.2 := by
  obtain ⟨C,hC,R,hR⟩ := h
  let S := times 2 ×ˢ closedBall (0 : Plane) R
  have hk : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn (fun z : Label => power m z.2 * ‖f z‖) S :=
    ((Parabolic.Continuation.Weight.smooth _).continuous.comp continuous_snd).continuousOn.mul
      ((hf.mono (fun _ hw => ⟨hw.1,mem_univ _⟩)).norm)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  have he (z : Label) (hz : z ∈ interior) : ‖f z‖ ≤ max C D * power (-(m:ℝ)) z.2 := by
    by_cases hr : R < ‖z.2‖
    · exact (hR z hz hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (power_pos _ _).le)
    have hh := (le_abs_self _).trans (hD z ⟨(interior_sub hz).1,mem_closedBall_zero_iff.mpr
      (le_of_not_gt hr)⟩)
    rw [power,Real.rpow_neg (Parabolic.Continuation.Weight.pos _).le,← div_eq_mul_inv]
    exact (le_div_iff₀' (power_pos _ _)).mpr (hh.trans (le_max_right _ _))
  have hi : closure interior = box 2 := by
    unfold interior box times Parabolic.Graph.strip
    rw [closure_prod_eq,closure_Ioo (by norm_num : (-2:ℝ) ≠ 2),closure_univ]
  rw [← hi] at hf ⊢
  exact le_on_closure he hf.norm
    (continuous_const.mul ((Parabolic.Continuation.Weight.smooth _).continuous.comp
      continuous_snd)).continuousOn

namespace ArcChart

variable (B : ArcChart F w d)

def mark : Label →L[ℝ] Space := (ContinuousLinearMap.inr ℝ ℝ Label).comp B.align

theorem mark_norm (z : Label) : ‖(B.mark z).2.2‖ = ‖z.2‖ := B.change_norm z.2

theorem mark_mem {z : Label} (hz : z ∈ interior) : B.mark z ∈ B.U := B.mem (B.align_inside hz)

variable {B} {A : Ambient → V}

theorem Fixed.word {x : V} (h : B.Fixed A x) (l : Word) (hx : x = 0) :
    ∃ (v : Space → V) (a : ℝ → V), Fast v a ∧ a 0 = 0 ∧ ContDiffOn ℝ ∞ v B.U ∧
      EqOn (jet 2 (A ∘ F.X w) l) (v ∘ B.mark) interior := by
  induction l with
  | nil =>
    obtain ⟨u,a,hu,hl,ha,he⟩ := h.witness
    refine ⟨B.pull u,a,hl,ha.trans hx,?_,?_⟩
    · intro p hp
      exact (hu p hp).comp_contDiffWithinAt p (B.smooth_X.prodMk contDiffOn_fst p hp)
    intro z hz
    have hs : F.X w z ∈ F.inside w :=
      ⟨F.mem w (interior_sub hz),by rw [F.u_X w (interior_sub hz)]; exact hz.1⟩
    change A (F.X w z) = u (B.X (atZero (B.align z)),0)
    rw [B.align_X hz]
    exact he _ hs
  | cons i l ih =>
    obtain ⟨v,a,hv,_,hs,he⟩ := ih
    refine ⟨diff (B.mark (direction i)) v,fun _ => 0,?_,rfl,?_,?_⟩
    · exact (hv.deriv (B.mark (direction i))).right (.of_forall fun _ => (map_zero _).symm)
    · exact (hs.fderiv_of_isOpen B.open_set (m := ∞) (by simp)).clm_apply contDiffOn_const
    intro z hz
    have hh := he.eventuallyEq_of_mem (interior_open.mem_nhds hz)
    have hd := (hs.contDiffAt (B.open_set.mem_nhds (B.mark_mem hz))).differentiableAt (by simp)
    simp only [jet]
    rw [fderivWithin_of_mem_nhds (mem_of_superset (interior_open.mem_nhds hz) interior_sub),
      hh.fderiv_eq,(hd.hasFDerivAt.comp z B.mark.hasFDerivAt).fderiv]
    rfl

theorem Fixed.rapid (h : B.Fixed A 0) : Rapid F w A := by
  have hs : ContDiffOn ℝ ∞ (A ∘ F.X w) (box 2) :=
    h.smooth.comp (F.smooth_X w) (fun _ hz => F.mem w hz)
  have hjet (l : Word) : ContDiffOn ℝ ∞ (jet 2 (A ∘ F.X w) l) (box 2) := by
    induction l with
    | nil => exact hs
    | cons i l ih =>
      exact (ih.fderivWithin (Continuity.box_unique (by norm_num)) (m := ∞) (by simp)).clm_apply
        contDiffOn_const
  refine ⟨hs,fun l L _ => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge L
  obtain ⟨u,a,hu,ha,_,he⟩ := h.word l rfl
  obtain ⟨C,hC,R,hR⟩ := hu.base.small m
  have hb : ∃ K : ℝ, 0 ≤ K ∧ Tail (fun z => ‖jet 2 (A ∘ F.X w) l z‖ ≤
      K * power (-(m:ℝ)) z.2) := by
    refine ⟨C,hC,R,fun z hz hr => ?_⟩
    have hh := hR _ (B.align_inside hz) ((B.change_norm z.2).symm ▸ hr)
    change ‖u (B.mark z) - a 0‖ ≤ C * power (-(m:ℝ)) (B.mark z).2.2 at hh
    rw [ha,sub_zero,power,bracket,B.mark_norm] at hh
    exact (congrArg norm (he hz)).trans_le hh
  obtain ⟨D,hD,hb'⟩ := full (hjet l).continuousOn hb
  exact ⟨D,hD,fun z hz => (hb' z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Parabolic.Continuation.Weight.one_le _)
      (neg_le_neg hm)) hD)⟩

end ArcChart
end Curvature.Initial.AngularDecay
