import Curvature.Registration.WaveHit.Motion

/-!
# Hitting both normal segments

For `st:fd217-1:wave-hit`, the source line first hits the graph at the
chosen target time. The label of the target endpoint is then fixed.
Monotonicity against the opposite graph ensures that both complete
segments lie in the same comparison domains.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit.Patch

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "A" => 𝓘(ℝ,Target)

variable {E E' H H' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {g' : BilinearField I' M'} {t : M → ℝ} {t' : M' → ℝ}
    {ι : N → M} {ι' : N → M'} {F : ℝ × N → M} {F' : ℝ × N → M'}
    {a b s : ℝ} {x : N} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph N X}
    (P : Patch I g t ι F G χ b) (Q : Patch I' g' t' ι' F' G χ b)

theorem overlap_segment {u : ℝ} (hs : s ∈ Ioo 0 b) (hu : u ∈ Ioo 0 b)
    (hx : ∀ v ∈ Icc 0 u, F (v,x) ∈ P.W ∧ ‖spatial P.Y (F (v,x))‖ < 5/2)
    (he : P.gap Q x s u = 0) :
    ∀ v ∈ Icc 0 u, F (v,x) ∈ P.overlap Q := by
  intro v hv
  obtain ⟨hp,hz⟩ := hx v hv
  have ht := P.flow_time v ⟨hv.1,hv.2.trans hu.2.le⟩ x
  refine ⟨hp,ht.trans_lt (hv.2.trans_lt hu.2),hz,?_⟩
  have hh := (P.gap_decreasing Q (Ioo_subset_Icc_self hs) hu.2.le
    (fun r hr => (hx r hr).1)).antitoneOn hv (right_mem_Icc.mpr hu.1.le) hv.2
  rw [he,gap,sub_nonneg] at hh
  exact ((Q.height _ (P.coordinates _ hp).2.1).2.1 (Ioo_subset_Icc_self hs)
    (right_mem_Icc.mpr Q.pos.le) hs.2).trans_le hh

theorem crossing (hs : s ∈ Ioo 0 b) (hx : x ∈ χ.source) (h₀ : χ x = 0)
    (hi : 4*s < ∫ v in Icc (0:ℝ) b, lapse I g t (F (v,x))) :
    ∃ r ∈ Ioo 0 b, P.gap Q x s r = 0 := by
  have hc := P.center x hx h₀
  have hm (v) (hv : v ∈ Icc 0 b) := (hc v hv).1
  have hs' := Ioo_subset_Icc_self hs
  have hv := P.gap_end Q hs' hm hi
  have ht : 0 < P.gap Q x s 0 := by
    have hz := (P.coordinates _ (hm 0 (left_mem_Icc.mpr P.pos.le))).2.1
    have hh := (Q.height _ hz).2.1 (left_mem_Icc.mpr Q.pos.le) hs' hs.1
    have hy := P.time_eq (hm 0 (left_mem_Icc.mpr P.pos.le))
    rw [P.flow_time 0 (left_mem_Icc.mpr P.pos.le),(P.height _ hz).2.2.1] at hy
    refine sub_pos.mpr ?_
    exact hh.trans_eq ((Q.height _ hz).2.2.1.trans hy.symm)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' P.pos.le (P.gap_continuous Q hs' le_rfl hm)
    (show (0:ℝ) ∈ Icc (P.gap Q x s b) (P.gap Q x s 0) from ⟨hv.le,ht.le⟩)
  exact ⟨r,⟨lt_of_le_of_ne hr.1 (fun h => ht.ne' (h.symm ▸ he)),
    lt_of_le_of_ne hr.2 (fun h => hv.ne (h ▸ he))⟩,he⟩

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

include P Q in
theorem hit (hs : s ∈ Ioo 0 b) (hx : x ∈ χ.source) (h₀ : χ x = 0)
    (hi : 4*s < ∫ v in Icc (0:ℝ) b, lapse I g t (F (v,x))) :
    Hit I I' g g' t t' ι ι' F F' b b s x := by
  obtain ⟨r,hr,he⟩ := P.crossing Q hs hx h₀ hi
  have hc := P.center x hx h₀
  have hr' := Ioo_subset_Icc_self hr
  have hs' := Ioo_subset_Icc_self hs
  let z := spatial P.Y (F (r,x))
  have hz : ‖z‖ < 2 := (hc r hr').2
  obtain ⟨y,hy,hy'⟩ := Q.reach s hs' z hz
  have ha := P.overlap_segment Q hs hr (fun v hv => by
    obtain ⟨hu,hz⟩ := hc v ⟨hv.1,hv.2.trans hr.2.le⟩
    exact ⟨hu,hz.trans (by norm_num)⟩) he
  have hm := ha r (right_mem_Icc.mpr hr.1.le)
  have heq : Q.Y (F' (s,y)) = P.Y (F (r,x)) := by
    rw [hy,Q.value s hs' z (mem_ball_zero_iff.mpr (hz.trans (by norm_num))),
      ← show P.Y (F (r,x)) 0 = Q.f s z from sub_eq_zero.mp he]
    exact Einstein.point_spacePart _
  have hb : Q.gap P y r s = 0 := by
    rw [gap,spatial,heq,sub_eq_zero]
    have hh := P.time_eq hm.1
    rwa [P.flow_time _ hr'] at hh
  have hb' := Q.overlap_segment P hr hs hy' hb
  obtain ⟨hq,hY⟩ := P.send_spec Q hm
  exact ⟨r,hr,y,P.transition Q,P.transition_match Q,ha,hb',
    Q.inj hq.1 (hy' s (right_mem_Icc.mpr hs.1.le)).1 (hY.trans heq.symm)⟩

end Curvature.Registration.WaveHit.Patch
