import Curvature.Harmonic.Flat.Local

/-!
# Uniform ball charts on compact subsets

For `sc:harmonic:flat-development`, recenter a chart on each point
of its half-ball. Compactness gives a single positive radius, and
inverting the chart preserves both distances and the entire target ball.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat
variable {Y : Type*} [MetricSpace Y] {s : Set Y} {y z : Y} {r h : ℝ}

/-- The pointed chart hypothesis at one prescribed radius. -/
def ChartAtRadius (y : Y) (r : ℝ) : Prop :=
  ∃ f : Y → X, f y = 0 ∧ DistOn f (ball y r) ∧ SurjOn f (ball y r) (ball 0 r)

theorem ChartAtRadius.recenter (hy : ChartAtRadius y r) (hh : 0 < h)
    (hz : h + dist z y ≤ r) : ChartAtRadius z h := by
  obtain ⟨f,hf,hd,hs⟩ := hy
  have hsub := ball_subset_ball' hz
  have hz' := hsub (mem_ball_self hh)
  have hr : 0 < r := (add_pos_of_pos_of_nonneg hh dist_nonneg).trans_le hz
  refine ⟨fun w => f w - f z, sub_self _, fun u hu v hv => ?_, fun x hx => ?_⟩
  · rw [dist_sub_right]
    exact hd u (hsub hu) v (hsub hv)
  · have hx' : x + f z ∈ ball (f z) h := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hx
    have hz'' : dist (f z) 0 = dist z y := by
      rw [← hf]
      exact hd z hz' y (mem_ball_self hr)
    obtain ⟨w,hw,he⟩ := hs (ball_subset_ball' (by rwa [hz''] : h + dist (f z) 0 ≤ r) hx')
    refine ⟨w, ?_, by simp only [he, add_sub_cancel_right]⟩
    rwa [mem_ball, ← hd w hw z hz', he]

theorem Charts.uniform_radius (hc : Charts Y) (hk : IsCompact s) :
    ∃ h > 0, ∀ z ∈ s, ChartAtRadius z h := by
  refine hk.induction_on (p := fun t => ∃ h > 0, ∀ z ∈ t, ChartAtRadius z h)
    ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro a b hab ⟨h,hh,ha⟩
    exact ⟨h,hh,fun z hz => ha z (hab hz)⟩
  · rintro a b ⟨r,hr,ha⟩ ⟨t,ht,hb⟩
    have hh := lt_min hr ht
    refine ⟨min r t,hh,fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (ha z hz).recenter hh (by simp)
    · exact (hb z hz).recenter hh (by simp)
  · intro y _
    obtain ⟨r,hr,hy⟩ := hc y
    have hy' : ChartAtRadius y r := hy
    refine ⟨ball y (r/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      r/2, half_pos hr,fun z hz => hy'.recenter (half_pos hr) ?_⟩
    linarith [mem_ball.mp hz]

theorem DistOn.chart_inverse {f : Y → X} (hd : DistOn f (ball y r))
    (hr : 0 < r) (hf : f y = 0) (hs : SurjOn f (ball y r) (ball 0 r)) :
    ∃ g : X → Y, g 0 = y ∧ DistOn g (ball 0 r) ∧ SurjOn g (ball 0 r) (ball y r) ∧
      LeftInvOn g f (ball y r) := by
  letI : Nonempty Y := ⟨y⟩
  let g := Function.invFunOn f (ball y r)
  have hl : LeftInvOn g f (ball y r) := hd.injOn.leftInvOn_invFunOn
  have hu : RightInvOn g f (ball 0 r) := hs.rightInvOn_invFunOn
  have hm : MapsTo g (ball 0 r) (ball y r) := hs.mapsTo_invFunOn
  refine ⟨g,by rw [← hf, hl (mem_ball_self hr)],?_,?_,hl⟩
  · intro u hu' v hv'
    rw [← hd _ (hm hu') _ (hm hv'), hu hu', hu hv']
  · intro z hz
    refine ⟨f z, ?_, hl hz⟩
    rwa [mem_ball, ← hf, hd z hz y (mem_ball_self hr)]

end Curvature.Harmonic.Flat
