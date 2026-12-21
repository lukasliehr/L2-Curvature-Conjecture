import Curvature.Initial.GraphExtension.Open

/-!
# Rapid correction on the closed prefix

Restrict the weighted estimates of the constant family along the
zero parameter. On the common strip its within-derivatives agree
with the ordinary derivatives of the open extension, also at the caps.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip)
open Continuity (Incoming times box region box_unique)
open Sobolev (Domain)
open Parabolic.Continuation

variable {b c : ℝ} {S : WithTop ℝ} {g k : Field} {f : Label → ℝ}

private def insert : Label →L[ℝ] Pointwise.Point (Domain 0) :=
  ContinuousLinearMap.inr ℝ (Domain 0) Label

theorem on_box (h : Graph.Rising (Iio c) f) (hbc : b < c) (hb : -2 < b)
    (u : ClosedSolution g k (-2) b) (hd : Local.Prepared 1 g k)
    (hz : ∀ y, u.r (-2,y) = 0)
    (he : EqOn (fun z => f z-z.1) u.r (box b)) (n m : ℕ) (v : Fin n → Label) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b, ‖iteratedFDeriv ℝ n (fun z => f z-z.1) w v‖ ≤
      C * Weight.power (-(m:ℝ)) w.2 := by
  let p := u.extension.path.restrict u.inside
  let F := p.family hb
  have hh : Weighted.Incoming (-2) b 1 univ F.value :=
    WeightedJets.incoming hd.continuation u hb hz
  have eq : EqOn (fun z => f z-z.1) (F.value ∘ insert) (box b) :=
    fun w hw => (he hw).trans (p.family_value hb hw).symm
  have hk : IsCompact ({(0:Domain 0)} : Set (Domain 0)) := isCompact_singleton
  obtain ⟨C,hC,H⟩ := Decay.jets hb isOpen_univ F.joint hh.bounded hh.rapid n
    (fun i => insert (v i)) _ hk (subset_univ _) m (Nat.cast_nonneg _)
  have he' : insert ⁻¹' Pointwise.strip (-2) b univ = box b :=
    Set.ext fun _ => ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
  have hu : UniqueDiffOn ℝ (insert ⁻¹' Pointwise.strip (-2) b univ) := he'.symm ▸ box_unique hb
  refine ⟨C,hC,fun w hw => ?_⟩
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hc : ContDiffAt ℝ n (fun z => f z-z.1) w :=
    ((h.smooth.sub contDiffOn_fst).contDiffAt (h.open_strip.mem_nhds
      (show w ∈ strip (Iio c) from ⟨hw.1.2.trans_lt hbc,trivial⟩))).of_le hn
  have hs : insert w ∈ Pointwise.strip (-2) b univ := ⟨mem_univ _,hw⟩
  have heq := insert.iteratedFDerivWithin_comp_right F.joint F.unique hu hs hn
  rw [he'] at heq
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (box_unique hb) hc hw,
    iteratedFDerivWithin_congr eq hw,heq]
  rw [Weight.power,Real.rpow_neg (Weight.pos _).le,← div_eq_mul_inv]
  exact (le_div_iff₀' (Weight.power_pos (m:ℝ) w.2)).mpr (H (0,w) ⟨rfl,hw⟩)

theorem speed_bound (h : Graph.Rising (Iio c) f) (hbc : b < c) (hb : -2 < b)
    (hr : ∀ (n m : ℕ) (v : Fin n → Label), ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b,
      ‖iteratedFDeriv ℝ n (fun z => f z-z.1) w v‖ ≤ C * Weight.power (-(m:ℝ)) w.2) :
    ∃ δ > 0, ∀ w ∈ box b, δ ≤ speed f w := by
  obtain ⟨C,hC,hE⟩ := hr 1 1 (fun _ => (1,0))
  have hs : box b ⊆ strip (Iio c) := fun _ hw => ⟨hw.1.2.trans_lt hbc,trivial⟩
  let K := times b ×ˢ closedBall (0:Plane) (2*C)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hk' : K ⊆ box b := prod_mono Subset.rfl (subset_univ _)
  have hn : K.Nonempty := ⟨(-2,0),left_mem_Icc.mpr hb.le,mem_closedBall_self (by positivity)⟩
  obtain ⟨w,hw,H⟩ := hk.exists_isMinOn hn (h.smooth_speed.continuousOn.mono (hk'.trans hs))
  refine ⟨min (speed f w) (1/2),lt_min (h.positive _ (hs (hk' hw))) (by norm_num),?_⟩
  intro z hz
  by_cases hu : ‖z.2‖ ≤ 2*C
  · exact (min_le_left _ _).trans (H (show z ∈ K from ⟨hz.1,mem_closedBall_zero_iff.mpr hu⟩))
  have he := hE z hz
  have hd := (h.smooth.contDiffAt (h.open_strip.mem_nhds (hs hz))).differentiableAt (by simp)
  have he' : |speed f z - 1| ≤ C / Weight.bracket z.2 := by
    rw [h.speed_eq (hs hz)]
    rw [iteratedFDeriv_one_apply,fderiv_fun_sub hd differentiableAt_fst,
      fderiv_fst,Weight.power,Nat.cast_one,Real.rpow_neg_one,← div_eq_mul_inv] at he
    exact he
  have ht : C / Weight.bracket z.2 ≤ 1/2 :=
    (div_le_iff₀ (Weight.pos _)).mpr (by linarith [Weight.norm_le z.2])
  exact (min_le_right _ _).trans (by linarith only [(abs_le.mp (he'.trans ht)).1])

theorem chart (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : -1 ≤ b) (hbc : b < c) (hc : (c:WithTop ℝ) < S) :
    Chart g k b c (plus u.solution.f) := by
  have h := rising u hflat hc
  have hb' : -2 < b := by linarith
  have hs := (WithTop.coe_lt_coe.mpr hbc).trans hc
  obtain ⟨v,_,he⟩ := WeightedJets.extend u.solution hb' hs
  have hz : ∀ y, v.r (-2,y) = 0 := by
    rw [he]
    intro y
    exact add_left_cancel (u.initial y)
  have he' : EqOn (fun z => plus u.solution.f z-z.1) v.r (box b) := by
    rw [he]
    intro z hz
    change plus u.solution.f (z.1,z.2) - z.1 = _
    rw [plus_at hz.1.1]
    exact add_sub_cancel_left _ _
  have hr := on_box h hbc hb' v hd hz he'
  refine ⟨hd,hbc,hb,h,speed_bound h hbc hb' hr,?_,hr⟩
  rintro ⟨t,y⟩ ht
  rw [slope_at ht.1.1]
  exact (u.slope _ ⟨ht.1.1,(WithTop.coe_le_coe.mpr ht.1.2).trans_lt hs⟩ _).le.trans
    (ε₀_le.trans (by norm_num))

end Curvature.Initial.GraphExtension
