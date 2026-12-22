import Curvature.Initial.IncomingMultipliers.State
import Curvature.Initial.IncomingCoefficients.Basic

/-!
# All closed slices with common input constants

Lemma 53.22 (`st:fd067-2:incoming`). The state uses the
rotated Cartesian coordinates in the same graph as the trace
data. Its three groups of source fields have a common bound in
the horizontal half-order norm. The cap used for all ambient
derivatives is the one supplied by the prefix.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Slice (A B : ℝ) where
  g : Field
  k : Field
  f : Label → ℝ
  dt : Label → ℝ
  b : ℝ
  d : ℝ
  ε : ℝ
  scale : 2 ≤ d
  nonneg : 0 ≤ ε
  small : d^2 * ε ≤ 1
  data : Local.SmoothData g k
  graph : GraphMeasures.Data b g f dt
  pref : Continuity.Prefix b f dt
  traces : Incoming.Result b pref.cap d ε g k f dt A
  coefficients : IncomingCoefficients.Result b d ε g f dt B
  time : ℝ
  mem : time ∈ times b

namespace Slice
variable {A B : ℝ} (s : Slice A B)


abbrev atPoint (y : Plane) : Label := (s.time,y)

theorem inside (y : Plane) : s.atPoint y ∈ Continuity.box s.b := ⟨s.mem,trivial⟩

theorem parent (y : Plane) : s.atPoint y ∈ Continuity.box s.pref.cap :=
  Continuity.box_mono s.pref.le_cap (s.inside y)

abbrev point (y : Plane) := Φ s.f (s.atPoint y)
abbrev metric (y : Plane) := s.g (s.point y)
abbrev tilt (y : Plane) := slope s.f (s.atPoint y)
abbrev lapse (y : Plane) := Continuity.a s.g s.f s.dt (s.atPoint y)

def z (y : Plane) := State.pack (s.metric y) (s.tilt y) (s.lapse y)

theorem range (y : Plane) : s.z y ∈ State.K := by
  let G := Einstein.symmetric (s.metric y)
    (Matrix.isHermitian_iff_isSymm.mp (s.graph.definite _).isHermitian)
  refine ⟨(G,s.tilt y,s.lapse y),⟨?_,mem_closedBall_zero_iff.mpr
    (s.graph.tilt _ (s.inside y)),?_⟩,rfl⟩
  · intro v
    rw [← Parabolic.Graph.form_dot]
    exact s.graph.bounds _ _
  · have hs : 3/4 ≤ s.lapse y ∧ s.lapse y ≤ 5/4 := s.graph.lapse _ (s.inside y)
    change 1/2 ≤ s.lapse y ∧ s.lapse y ≤ 2
    constructor <;> linarith

theorem smooth_point : ContDiff ℝ ∞ s.point :=
  contDiffOn_univ.mp (s.graph.smooth_graph.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ _ => ⟨s.mem,trivial⟩)

theorem smooth_metric : ContDiff ℝ ∞ s.metric := s.graph.metric.comp s.smooth_point

theorem smooth_tilt : ContDiff ℝ ∞ s.tilt :=
  contDiffOn_univ.mp (s.graph.smooth_slope.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ _ => ⟨s.mem,trivial⟩)

theorem smooth_lapse : ContDiff ℝ ∞ s.lapse :=
  contDiffOn_univ.mp ((s.pref.smooth_a s.data.metric s.data.positive).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun y _ => s.parent y)

theorem smooth_state : ContDiff ℝ ∞ s.z := by
  apply contDiff_pi.mpr
  rintro (⟨i,j⟩|i|_)
  · exact (RicciCoordinates.coord i j).contDiff.comp s.smooth_metric
  · exact (EuclideanSpace.proj i).contDiff.comp s.smooth_tilt
  · exact s.smooth_lapse

def samples (A B : ℝ) : Samples (Slice A B) where
  z := z
  t s := s.d^2 * s.ε
  pos s := mul_nonneg (sq_nonneg _) s.nonneg
  small := Slice.small
  K := State.K
  compact := State.compact
  range := Slice.range
  regular := Slice.smooth_state

abbrev theta (i j : Fin 3) (y : Plane) :=
  Continuity.thetaExt s.pref.cap s.g s.f s.dt (s.atPoint y) (axis i) (axis j)

abbrev v (i : Fin 3) (y : Plane) :=
  SpatialBounds.v s.pref.cap s.g s.f s.dt (s.atPoint y) (axis i)

abbrev dg (i j l : Fin 3) (y : Plane) := grad s.g (s.point y) i j l

theorem theta_bound (i j : Fin 3) :
    Formula (samples A B) (fun s => s.theta i j) :=
  .trace ⟨|A|,abs_nonneg _,fun s => (s.traces.theta_half _ s.mem i j).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self A) ((samples A B).pos s)))⟩

theorem v_bound (i : Fin 3) : Formula (samples A B) (fun s => s.v i) := by
  refine .trace ⟨|A|,abs_nonneg _,fun s => (s.traces.v_half _ s.mem i).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp := s.scale
  have he := s.nonneg
  change _ ≤ |A| * (s.d^2 * s.ε)
  exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right (by nlinarith : s.d ≤ s.d^2) he)
    (mul_nonneg (by linarith) he) (abs_nonneg _)

theorem dg_bound (i j l : Fin 3) : Formula (samples A B) (fun s => s.dg i j l) := by
  refine .trace ⟨|A|,abs_nonneg _,fun s => (s.traces.metric_half _ s.mem i j l).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp := s.scale
  change _ ≤ |A| * (s.d^2 * s.ε)
  exact mul_le_mul (le_abs_self _) (le_mul_of_one_le_left s.nonneg (by nlinarith))
    s.nonneg (abs_nonneg _)

end Slice
end Curvature.Initial.IncomingMultipliers
