import Curvature.Geometry.Distance

/-!
# Finite trees of centres in a length ball

For `st:fd019-2:select-samples`, the children of each centre cover a
neighbourhood of radius twice the mesh. The length-distance lemma gives
a point within one mesh width of the desired endpoint, still inside
the prescribed open ball. This lets one induct on the number of steps.
-/

open Metric
noncomputable section

namespace Curvature.Harmonic.Selection

variable {Y : Type*} [MetricSpace Y] {p : Y} {R δ : ℝ}

/-- Cut a nearly shortest path at a slightly smaller distance than r.
Neither the endpoint nor the intermediate point needs a shortest path. -/
private theorem predecessor (h : HasApproximateSegments Y) (hδ : 0 < δ)
    {r : ℝ} (hr : 0 < r) (z : ball p R) (hz : dist p z.val < r + δ) :
    ∃ y : ball p R, dist p y.val < r ∧ dist y.val z.val < δ := by
  rcases lt_or_ge (dist p z.val) r with hz' | hz'
  · exact ⟨z,hz',by simpa using hδ⟩
  obtain ⟨s,hs,hsr⟩ := exists_between (max_lt hr (by linarith : dist p z.val - δ < r))
  obtain ⟨hs₀,hs'⟩ := max_lt_iff.mp hs
  obtain ⟨y,hy,hy'⟩ := h p z s (s + δ - dist p z.val) hs₀.le (hsr.le.trans hz') (by linarith)
  have hyR : dist p y < R := hy.trans_lt (hsr.trans_le hz' |>.trans (mem_ball'.mp z.property))
  exact ⟨⟨y,mem_ball'.mpr hyR⟩,hy.trans_lt hsr,by change dist y z.val < δ; linarith⟩

/-- At generation m the words of exactly m letters cover all points
at distance less than (m+1)δ. The empty word represents the basepoint. -/
theorem generation {A : Type*} (h : HasApproximateSegments Y) (hR : 0 < R) (hδ : 0 < δ)
    (child : ball p R → A → ball p R)
    (hc : ∀ q z : ball p R, dist q.val z.val < 2 * δ →
      ∃ a, dist z.val (child q a).val < δ) (m : ℕ) :
    ∃ F : (Fin m → A) → ball p R, ∀ z : ball p R, dist p z.val < (m+1:ℝ)*δ →
      ∃ w, dist z.val (F w).val < δ := by
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨p,mem_ball_self hR⟩,fun z hz => ⟨Fin.elim0,?_⟩⟩
    simpa [dist_comm] using hz
  | succ m ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨fun w => child (F (Fin.tail w)) (w 0),fun z hz => ?_⟩
    rw [Nat.cast_succ,add_mul,one_mul] at hz
    obtain ⟨y,hy,hyz⟩ := predecessor h hδ (by positivity) z hz
    obtain ⟨w,hw⟩ := hF y hy
    have hd := dist_triangle (F w).val y.val z.val
    rw [dist_comm y.val] at hw
    obtain ⟨a,ha⟩ := hc (F w) z (by linarith)
    refine ⟨Fin.cons a w,?_⟩
    simpa only [Fin.cons_zero,Fin.tail_cons] using ha

end Curvature.Harmonic.Selection
