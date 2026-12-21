import Curvature.Initial.GraphExtension.Decay.Operations

/-!
# Decaying derivatives of the incoming graph

All heights are measured relative to unit speed. The slope
converges rapidly to zero and the speed to one, with their full
jets in the open chart, including the two attained prefix faces.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic.Graph (Label Plane Ambient speed strip slope Φ)
open Parabolic
open Sobolev (directional axis)
open Continuity (box)
open Decay (Base Level Fast Tail d)

namespace Decay

theorem append_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List Label) (v : Label) (u : Label → V) :
    directional (l ++ [v]) u = directional l (d v u) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,directional,ih]

theorem Fast.of_words {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℝ} {u : Label → V} (h : ∀ l, Base b (directional l u) 0) : Fast b u 0 := by
  intro n
  induction n generalizing u with
  | zero => exact h []
  | succ n ih =>
    refine ⟨h [],fun v => ih fun l => ?_⟩
    rw [← append_one]
    exact h _

end Decay

namespace Chart

variable {b c : ℝ} {g k : Graph.Field} {f : Label → ℝ} (h : Chart g k b c f)

include h

theorem on_open {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : Label → V} {a : V} (hu : Fast b u a) (he : EqOn v u (strip (Iio c))) :
    Fast b v a :=
  hu.congr (Tail.on_box fun _ hw => he.eventuallyEq_of_mem
    (h.rising.open_strip.mem_nhds (h.subset hw)))

theorem flat_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : Label → V} {a : V} (hu : Fast b u a)
    (he : ∀ w ∈ strip (Iio c), 1 < ‖w.2‖ → v w = u w) : Fast b v a := by
  refine hu.congr ⟨1,fun w hw hr => ?_⟩
  have hc : Continuous (fun w : Label => ‖w.2‖) := continuous_snd.norm
  filter_upwards [h.rising.open_strip.eventually_mem (h.subset hw),
    hc.continuousAt.eventually (lt_mem_nhds hr)] with z hz hz' using he z hz hz'

theorem remainder_fast : Fast b (fun w => f w - w.1) 0 := by
  let u := fun w : Label => f w - w.1
  have hs : ContDiffOn ℝ ∞ u (strip (Iio c)) := h.rising.smooth.sub contDiffOn_fst
  apply Fast.of_words
  intro l
  have hc : ContDiffOn ℝ ((1:ℕ):ℕ∞ω) (directional l u) (strip (Iio c)) :=
    Sobolev.directional_contDiffOn h.rising.open_strip
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (1+l.length))) le_rfl
  refine ⟨Tail.on_box fun _ hw => ?_,fun m => ?_⟩
  · simpa only [Nat.cast_one] using hc.contDiffAt (h.rising.open_strip.mem_nhds (h.subset hw))
  obtain ⟨C,hC,hb⟩ := h.rapid l.length m l.get
  refine ⟨C,hC,Tail.on_box fun w hw => ?_⟩
  have he := Sobolev.directional_eq_iteratedFDeriv h.rising.open_strip
    (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl l.length))
    le_rfl l.get (h.subset hw)
  rw [List.ofFn_get] at he
  change ‖directional l u w - 0‖ ≤ _
  rw [sub_zero,he]
  exact hb _ hw

theorem remainder_diff (w : Label) (hw : w ∈ strip (Iio c)) (v : Label) :
    d v (fun z => f z - z.1) w = fderiv ℝ f w v - v.1 := by
  have hd := (h.rising.smooth.contDiffAt (h.rising.open_strip.mem_nhds hw)).differentiableAt
    (by simp)
  exact DFunLike.congr_fun (hd.hasFDerivAt.sub hasFDerivAt_fst).fderiv v

theorem speed_fast : Fast b (speed f) 1 := by
  have hh := (h.remainder_fast.deriv (1,0)).add (Fast.const 1)
  rw [zero_add] at hh
  refine h.on_open hh fun w hw => ?_
  rw [h.rising.speed_eq hw,h.remainder_diff w hw]
  exact (sub_add_cancel _ _).symm

theorem slope_fast : Fast b (slope f) 0 := by
  apply Fast.euclidean
  intro i
  refine h.on_open (h.remainder_fast.deriv (0,axis i)) fun w hw => ?_
  rw [h.remainder_diff w hw]
  have hd := (h.rising.smooth.contDiffAt (h.rising.open_strip.mem_nhds hw)).differentiableAt
    (by simp)
  change slope f w i = _ - 0
  rw [sub_zero]
  exact (((hd.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2))
    |>.hasLineDerivAt (axis i)).lineDeriv)

theorem conormal_fast : Fast b (fun w => Graph.q (slope f w)) (axis (Fin.last 2)) := by
  have hh := ((h.slope_fast.apply contDiff_id.neg).pair (Fast.const (1:ℝ))).linear Graph.pointMap
  have he : Graph.pointMap (-((0:Plane)),1) = axis (Fin.last 2) := by
    rw [neg_zero]
    exact Graph.Coefficient.point_last
  exact he ▸ hh

theorem direction_fast (v : Ambient) : Fast b (fun w => Continuity.direction f (speed f) w v)
    (⟪axis (Fin.last 2),v⟫,Graph.horizontal v) := by
  have hs := h.speed_fast.inv one_ne_zero
  have hp := h.conormal_fast.apply (φ := fun z => ⟪z,v⟫) (contDiff_id.inner ℝ contDiff_const)
  have hc := (hs.mul hp).pair (Fast.const (Graph.horizontal v))
  rw [inv_one,one_mul] at hc
  exact hc

end Chart
end Curvature.Initial.GraphExtension
