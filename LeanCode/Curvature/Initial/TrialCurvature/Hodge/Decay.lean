import Curvature.Initial.TrialCurvature.Basic
import Curvature.Initial.PrefixTilt.Decay
import Curvature.Initial.Planar.Hodge

/-!
# Decay of horizontal derivatives on a trial prefix

For `st:fd067-2:curvature`, all spatial rows are planar fields
with fourth-order decay. Use the actual graph on the two caps by
restricting the open extension, which agrees on entire leaves.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane spatial slope hessian strip)
open Continuity (times box)
open GraphExtension (plus)
open GraphExtension.Decay (Fast)
open Propagation (Controlled Vanishes)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)
open Planar (D)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f : Label → ℝ} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}


namespace Hodge

structure Entry (b c : ℝ) (v : Label → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ v (strip (Iio c))
  decay : Fast b v 0

variable (h : GraphExtension.Chart g k b c (plus f))
    {v : Label → ℝ}

include h in
theorem slope_entry (j : Fin 2) : Entry b c (spatial j (plus f)) := by
  refine ⟨(Parabolic.Graph.spatial_regular_step isOpen_Iio h.rising.smooth j).1,?_⟩
  have he := h.slope_fast.linear (EuclideanSpace.proj (𝕜 := ℝ) j)
  rw [map_zero] at he
  exact he

theorem slice_smooth (hv : Entry b c v) (hs : s < c) : ContDiff ℝ ∞ (fun y => v (s,y)) :=
  contDiffOn_univ.mp (hv.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ _ => ⟨hs,trivial⟩)

theorem slice_spatial (hv : Entry b c v) (hs : s < c) (i : Fin 2) :
    (fun y => spatial i v (s,y)) = D i (fun y => v (s,y)) :=
  funext fun y => ((slice_smooth hv hs).differentiable (by simp) y).lineDeriv_eq_fderiv

include h in
theorem next (hv : Entry b c v) (i : Fin 2) : Entry b c (spatial i v) := by
  refine ⟨(Parabolic.Graph.spatial_regular_step isOpen_Iio hv.smooth i).1,?_⟩
  have he := hv.decay.spatial.clm_apply (Fast.const (axis i))
  rw [_root_.zero_apply] at he
  refine h.on_open he ?_
  rintro ⟨s,y⟩ hz
  exact congrFun (slice_spatial hv hz.1 i) y

include h in
theorem control (hv : Entry b c v) : Controlled b v :=
  ⟨hv.smooth.continuousOn.mono h.subset,hv.decay⟩

include h in
theorem fast (hv : Entry b c v) (hs : s ∈ times b) :
    Planar.Fast (fun y => v (s,y)) := by
  obtain ⟨A,hA⟩ := (control h hv).vanish
  exact ⟨(slice_smooth hv (hs.2.trans_lt h.before)).continuous,A,hA.nonneg,
    fun y => hA.bound (s,y) ⟨hs,trivial⟩⟩

include h in
theorem field (hv : Entry b c v) (hs : s ∈ times b) :
    Planar.Field (fun y => v (s,y)) := by
  have ht := hs.2.trans_lt h.before
  refine ⟨slice_smooth hv ht,fast h hv hs,fun i => ?_,fun i j => ?_⟩
  · rw [← slice_spatial hv ht]
    exact fast h (next h hv i) hs
  rw [← slice_spatial hv ht,← slice_spatial (next h hv j) ht]
  exact fast h (next h (next h hv j) i) hs

theorem spatial_congr {f g : Label → ℝ} (he : ∀ y, f (s,y) = g (s,y)) (i : Fin 2) (y : Plane) :
    spatial i f (s,y) = spatial i g (s,y) := by rw [spatial,spatial,funext he]

include h in
theorem hessian_field (hs : s ∈ times b) (j k : Fin 2) :
    Planar.Field (fun y => hessian f (s,y) j k) := by
  have he := spatial_congr (spatial_congr (GraphExtension.plus_at (f := f) hs.1) k) j
  change Planar.Field (fun y => spatial j (spatial k f) (s,y))
  rw [← funext he]
  exact field h (next h (slope_entry h k) j) hs

include h in
theorem third_control (i j k : Fin 2) : Vanishes b (fun w => third f w i j k) := by
  refine (control h (next h (next h (slope_entry h k) j) i)).vanish.congr ?_
  rintro ⟨s,y⟩ hs
  exact (spatial_congr (spatial_congr
    (spatial_congr (GraphExtension.plus_at (f := f) hs.1.1) k) j) i y).symm

end Hodge

end Curvature.Initial.TrialCurvature
