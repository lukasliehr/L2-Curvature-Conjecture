import Curvature.Initial.GraphMeasures.Basic

/-!
# Image of the closed strip

For `st:fd067-1:graph-measures`, both end heights are arbitrary.
The inverse graph time is continuous even at either end.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphMeasures.Data
open Parabolic.Graph
open Continuity (times box region leaf mem_leaf dV)

variable {b s : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem mem_region (x : Ambient) :
    x ∈ region b f ↔ f (-2,horizontal x) ≤ vertical x ∧ vertical x ≤ f (b,horizontal x) := by
  have ha : (-2:ℝ) ∈ times b := left_mem_Icc.mpr h.span.le
  have hb : b ∈ times b := right_mem_Icc.mpr h.span.le
  have hm := h.time.strictMono h.positive
  constructor
  · rintro ⟨⟨t,y⟩,ht,rfl⟩
    rw [vertical_Φ,horizontal_Φ]
    exact ⟨(hm y).monotoneOn ha ht.1 ht.1.1,(hm y).monotoneOn ht.1 hb ht.1.2⟩
  · intro hx
    have hc : ContinuousOn (fun t => f (t,horizontal x)) (times b) :=
      fun t ht => (h.derivative t ht _).continuousWithinAt
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc h.span.le hc
      (show vertical x ∈ Icc (f (-2,horizontal x)) (f (b,horizontal x)) from hx)
    change f (t,horizontal x) = vertical x at he
    exact ⟨(t,horizontal x),⟨ht,trivial⟩,by
      change point (horizontal x) (f (t,horizontal x)) = x
      rw [he,point_split]⟩

theorem closed_region : IsClosed (region b f) := by
  rw [show region b f = {x | f (-2,horizontal x) ≤ vertical x} ∩
    {x | vertical x ≤ f (b,horizontal x)} from Set.ext h.mem_region]
  exact (isClosed_le ((h.spatial (left_mem_Icc.mpr h.span.le)).continuous.comp
    horizontal.continuous) vertical.continuous).inter
    (isClosed_le vertical.continuous ((h.spatial (right_mem_Icc.mpr h.span.le)).continuous.comp
      horizontal.continuous))

theorem leaf_zero (hs : s ∈ times b) : dV g (leaf s f) = 0 := by
  apply Continuity.dV_ac g
  have hm : MeasurableSet (leaf s f) := by
    rw [show leaf s f = {x | vertical x = f (s,horizontal x)} from Set.ext mem_leaf]
    exact (isClosed_eq vertical.continuous
      ((h.spatial hs).continuous.comp horizontal.continuous)).measurableSet
  rw [← Continuity.volume_point.map_eq,Measure.map_apply pointMap.continuous.measurable hm,
    Measure.prod_apply (pointMap.continuous.measurable hm)]
  have he (y : Plane) : Prod.mk y ⁻¹' (pointMap ⁻¹' leaf s f) = {f (s,y)} := by
    ext z
    change point y z ∈ leaf s f ↔ z = f (s,y)
    rw [mem_leaf,vertical_point,horizontal_point]
  simp_rw [he,Real.volume_singleton]
  exact lintegral_zero

omit h in
theorem at_height (y : Plane) :
    {z | point y z ∈ region b f} = (fun t => f (t,y)) '' times b := by
  ext z
  constructor
  · rintro ⟨⟨t,y'⟩,ht,he⟩
    obtain ⟨rfl,hz⟩ := point_inj he
    exact ⟨t,ht.1,hz⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t,y),⟨ht,trivial⟩,rfl⟩

end Curvature.Initial.GraphMeasures.Data
