import Curvature.Initial.HorizontalCalculus.Basic
import Curvature.Initial.StripParabolic.Comparison
import Curvature.Initial.LapseBridge.Basic
import Curvature.Initial.Local.Rotations

/-!
# Realizing a single trial graph in the horizontal calculus

Lemma `st:fd062-2:products`. A single graph on the closed interval
is sufficient. The other directions in the carrier can be filled
by rotating the same graph. No regularity in those directions
is required or used.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.HorizontalGraph
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope metric horizontal)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box)
open ForcedStrip (Phase)
open HorizontalCalculus (Coeff LeafData symbols)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

section Realization

variable {C ε d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : TrialPrefix C ε g k Q u 2 d)
include H

theorem realization :
    ∃ (F : Phase) (w : Sphere), F.Q w = Q ∧ F.f w = u.solution.f ∧ F.dt w = u.solution.dt := by
  classical
  let w : Sphere := ⟨euclideanOperator Q (axis 2),by
    rw [Metric.mem_sphere,dist_zero_right,Local.norm_map H.chart.orthogonal,Sobolev.norm_axis]⟩
  let R (v : Sphere) := if v = w then Q else (Local.Rotation.exists_matrix v).choose
  have hr (v : Sphere) : (R v)ᵀ * R v = 1 ∧ euclideanOperator (R v) (axis 2) = v.val := by
    by_cases h : v = w
    · subst v
      simp only [R,if_pos rfl]
      exact ⟨H.chart.orthogonal,rfl⟩
    simp only [R,if_neg h]
    exact (Local.Rotation.exists_matrix v).choose_spec
  let U := fun z : Ambient × Sphere =>
    LapseBridge.phase H (euclideanOperator (R z.2)ᵀ z.1)
  have hi (v : Sphere) (z : Label) (hz : z ∈ box 2) :
      U (euclideanOperator (R v) (Φ u.solution.f z),v) = z.1 := by
    simp only [U,← euclideanOperator_mul,(hr v).1,euclideanOperator_one]
    rw [← GraphExtension.Phi_at (f := u.solution.f) hz.1.1 z.2]
    exact (LapseBridge.geometry H).inverse_time z ⟨LapseBridge.before H hz.1,trivial⟩
  refine ⟨⟨R,fun v => (hr v).1,fun v => (hr v).2,fun _ => u.solution.f,fun _ => u.solution.dt,
    fun _ => H.prefix,fun _ => H.flat,?_,U,hi⟩,w,if_pos rfl,rfl,rfl⟩
  intro _ z hz
  exact ⟨LapseBridge.domain H,LapseBridge.f H,(LapseBridge.chart H).rising.open_strip,
    ⟨LapseBridge.before H hz.1,trivial⟩,(LapseBridge.chart H).rising.smooth,
    fun _ ht => GraphExtension.plus_at ht.2.1.1 _⟩

end Realization

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

include H he

theorem smooth_u : ContDiffOn ℝ ∞ (fun x => F.u (x,w)) (F.S w) := by
  let L := euclideanOperator (F.Q w)ᵀ
  have hL (z : Label) (hz : z ∈ box 2) : L (F.X w z) = LapseBridge.X H z.1 z.2 := by
    rw [position he hz,LapseBridge.X_eq H hz.1]
    unfold L
    rw [← euclideanOperator_mul,F.orthogonal,euclideanOperator_one]
  have hm : MapsTo L (F.S w) (LapseBridge.U H) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hL z hz]
    exact LapseBridge.mem H (LapseBridge.before H hz.1) _
  refine ((LapseBridge.geometry H).time_smooth.comp L.contDiff.contDiffOn hm).congr ?_
  rintro _ ⟨z,hz,rfl⟩
  rw [F.u_X w hz,Function.comp_apply,hL z hz]
  exact ((LapseBridge.geometry H).inverse_time z ⟨LapseBridge.before H hz.1,trivial⟩).symm

theorem du {z : Label} (hz : z ∈ box 2) (v : Ambient) :
    F.du w (F.X w z) (euclideanOperator (F.Q w) v) =
      (Continuity.direction u.solution.f u.solution.dt z v).1 := by
  have hd := (smooth_u H he).differentiableOn (by simp) _ (F.mem w hz)
  have hu : EqOn ((fun x => F.u (x,w)) ∘ F.X w) Prod.fst (box 2) :=
    fun _ hw => F.u_X w hw
  rw [Phase.du,← StripParabolic.Transport.pull H.prefix he hz hd,Continuity.cartesian,
    fderivWithin_congr hu (hu hz),hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
      (Continuity.box_unique (by norm_num) _ hz)]
  rfl

theorem regular (x : Ambient) (hx : x ∈ F.S w) : F.du w x ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hi := du H he hz (axis 2)
  have hv := H.prefix.positive z hz
  intro h
  rw [h,_root_.zero_apply,Continuity.direction] at hi
  simp [Parabolic.Graph.q,axis,EuclideanSpace.inner_single_right] at hi
  exact hv.ne hi

end Curvature.Initial.HorizontalGraph
