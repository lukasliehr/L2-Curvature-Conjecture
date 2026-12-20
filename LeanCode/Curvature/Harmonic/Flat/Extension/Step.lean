import Curvature.Harmonic.Flat.Extension.Charts
import Curvature.Harmonic.Flat.Extension.Glue

/-!
# One step of the developing map

In `sc:harmonic:flat-development` each centred chart supplies an affine
continuation to a full ball. Agreement on convex intersections allows
us to extend an existing map on a ball by the uniform chart radius.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y : Type*} [MetricSpace Y] {s t : Set X} {r h R : ℝ} {u : X}
    {f g : X → Y} {p : Y}

theorem Local.eqOn_inter (hf : Local f s) (hg : Local g t) (hc : Charts Y)
    (hs : IsOpen s) (ht : IsOpen t) (cs : Convex ℝ s) (ct : Convex ℝ t)
    (hu : u ∈ s ∩ t) (he : f =ᶠ[𝓝 u] g) : EqOn f g (s ∩ t) :=
  (hf.mono (hs.inter ht) inter_subset_left).eqOn
    (hg.mono (hs.inter ht) inter_subset_right) hc (cs.inter ct).isPreconnected hu he

/-- Compose the inverse chart with the unique affine expression of
the original map near the centre. -/
theorem Local.extend_at (hf : Local f s) (hc : Charts Y)
    (hs : IsOpen s) (cs : Convex ℝ s) (hu : u ∈ s)
    (hh : 0 < h) (hy : ChartAtRadius (f u) h) :
    ∃ G : X → Y, DistOn G (ball u h) ∧ SurjOn G (ball u h) (ball (f u) h) ∧
      EqOn G f (ball u h ∩ s) := by
  obtain ⟨φ,hφ,hd,hsur⟩ := hy
  obtain ⟨ψ,_,hd',hsur',hleft⟩ := hd.chart_inverse hh hφ hsur
  have hn := ball_mem_nhds (f u) hh
  obtain ⟨A,hA⟩ := hf.affine_chart hu hd hn
  have h₀ : A u = 0 := hA.eq_of_nhds.symm.trans hφ
  have hm : MapsTo A (ball u h) (ball 0 h) := by
    intro z hz
    rwa [mem_ball, ← h₀, A.isometry.dist_eq]
  have ha : SurjOn A (ball u h) (ball 0 h) := by
    intro z hz
    obtain ⟨w,rfl⟩ := A.surjective z
    refine ⟨w, ?_, rfl⟩
    rwa [mem_ball, ← h₀, A.isometry.dist_eq] at hz
  have hD : DistOn (ψ ∘ A) (ball u h) :=
    hd'.comp (fun x _ y _ => A.isometry.dist_eq x y) hm
  refine ⟨ψ ∘ A,hD,hsur'.comp ha,?_⟩
  apply (hD.toLocal isOpen_ball).eqOn_inter hf hc isOpen_ball hs (convex_ball _ _) cs
    ⟨mem_ball_self hh,hu⟩
  filter_upwards [hA, (hf.continuousAt hu).preimage_mem_nhds hn] with z hz hz'
  exact (congrArg ψ hz.symm).trans (hleft hz')

/-- All lifts over a compact target ball admit one common radius,
including when there are infinitely many lifts. -/
theorem Local.uniform (hf : Local f univ) (hc : Charts Y)
    (hk : IsCompact (Metric.closedBall p R)) :
    ∃ h > 0, ∀ u, f u ∈ Metric.closedBall p R →
      DistOn f (ball u h) ∧ SurjOn f (ball u h) (ball (f u) h) := by
  obtain ⟨h,hh,hy⟩ := hc.uniform_radius hk
  refine ⟨h,hh,fun u hu => ?_⟩
  obtain ⟨G,hd,hs,he⟩ := hf.extend_at hc isOpen_univ convex_univ
    (mem_univ u) hh (hy _ hu)
  rw [inter_univ] at he
  refine ⟨fun x hx y hy => ?_, hs.congr he⟩
  rw [← he hx, ← he hy]
  exact hd x hx y hy

/-- Every pair of overlapping continuation balls has a common
neighbourhood of agreement inside the original ball. -/
theorem Local.enlarge (hf : Local f (ball 0 r)) (hc : Charts Y) (hr : 0 < r)
    (hh : 0 < h) (hy : ∀ u ∈ ball (0 : X) r, ChartAtRadius (f u) h) :
    ∃ G : X → Y, Local G (ball 0 (r+h)) ∧ EqOn G f (ball 0 r) := by
  letI : Nonempty Y := ⟨f 0⟩
  let U := ball (0 : X) r
  choose F hd _ he using fun u : U => hf.extend_at hc isOpen_ball (convex_ball _ _)
    u.property hh (hy u u.property)
  have he' (u v : U) : EqOn (F u) (F v) (ball (u : X) h ∩ ball (v : X) h) := by
    intro z hz
    have hm := midpoint_overlap (a := (u : X)) (b := (v : X)) (h := h) ⟨z,hz⟩
    have hm' := (convex_ball (0 : X) r).midpoint_mem u.property v.property
    have hn (w : U) (hw : midpoint ℝ (u : X) (v : X) ∈ ball (w : X) h) :
        F w =ᶠ[𝓝 (midpoint ℝ (u : X) (v : X))] f :=
      (he w).eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hw,hm'⟩)
    exact (hd u).toLocal isOpen_ball |>.eqOn_inter ((hd v).toLocal isOpen_ball) hc
      isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _) hm
      ((hn u hm.1).trans (hn v hm.2).symm) hz
  obtain ⟨G,hG,hG'⟩ := Local.glue (U := fun u : U => ball (u : X) h) (F := F)
    (fun u => (hd u).toLocal isOpen_ball) he' isOpen_ball (ball_cover hr hh)
  refine ⟨G,hG,fun z hz => ?_⟩
  exact (hG' ⟨z,hz⟩ (mem_ball_self hh)).trans (he ⟨z,hz⟩ ⟨mem_ball_self hh,hz⟩)

end Curvature.Harmonic.Flat
