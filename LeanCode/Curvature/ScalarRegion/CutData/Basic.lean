import Curvature.Bel.Phase.Chart
import Curvature.Bel.Realization.Density

/-!
# Shifted coordinates and the comparison graph

Definition 124.5 (`st:fm187-1:cut-data`). The time coordinate vector
can have nonzero shift. The shrinking radius is affine and the speed
condition is imposed only on its side.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

abbrev row := ChartPoint →L[ℝ] ℝ
abbrev timeAxis : ChartPoint := (1,0)

def column (d : ChartSpace →L[ℝ] ℝ) : ChartSpace →L[ℝ] ChartPoint :=
  d.prod (ContinuousLinearMap.id ℝ ChartSpace)

def areaWeight (G : Chart.Form ChartPoint) (d : ChartSpace →L[ℝ] ℝ) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Spatial => G (column d (Sobolev.axis i))
    (column d (Sobolev.axis j))).det

def causal (G : Chart.Form ChartPoint) (T Y : ChartPoint) : Prop :=
  Y ≠ 0 ∧ G Y Y ≤ 0 ∧ G Y T < 0

structure Cylinder where
  start : ℝ
  last : ℝ
  radius : ℝ
  outer : ℝ
  speed : ℝ
  width : start < last
  strict : radius < outer
  positive : 0 < speed
  remains : ∀ s ∈ Icc start last, 0 < radius - speed * (s - start)

namespace Cylinder

variable (R : Cylinder)

abbrev J := Icc R.start R.last
abbrev B : Set ChartSpace := ball 0 R.outer
abbrev core : Set ChartSpace := closedBall 0 R.radius
abbrev tube : Set ChartPoint := Prod.snd ⁻¹' R.B
abbrev allowed : Set ChartPoint := Prod.fst ⁻¹' R.J
abbrev O := R.tube ∩ R.allowed

def r (s : ℝ) := R.radius - R.speed * (s - R.start)

theorem r_le {s : ℝ} (hs : s ∈ R.J) : R.r s ≤ R.radius :=
  sub_le_self _ (mul_nonneg R.positive.le (sub_nonneg.mpr hs.1))

theorem open_tube : IsOpen R.tube := isOpen_ball.preimage continuous_snd
theorem closed_allowed : IsClosed R.allowed := isClosed_Icc.preimage continuous_fst

theorem mem_O {p : ChartPoint} : p ∈ R.O ↔ p.2 ∈ R.B ∧ p.1 ∈ R.J := Iff.rfl

theorem unique_time : UniqueDiffOn ℝ R.allowed := by
  have he : R.allowed = R.J ×ˢ (univ : Set ChartSpace) := by ext; simp [allowed]
  rw [he]
  exact (uniqueDiffOn_Icc R.width).prod isOpen_univ.uniqueDiffOn

theorem unique : UniqueDiffOn ℝ R.O := by
  rw [O,inter_comm]
  exact R.unique_time.inter R.open_tube

theorem core_subset : R.core ⊆ R.B := closedBall_subset_ball R.strict

theorem radius_pos : 0 < R.radius :=
  (R.remains R.start (left_mem_Icc.mpr R.width.le)).trans_le
    (R.r_le (left_mem_Icc.mpr R.width.le))

end Cylinder

structure CutData extends Cylinder where
  g : ChartPoint → Chart.Form ChartPoint
  T : ChartPoint → ChartPoint
  n : ChartPoint → ℝ
  metric : ∀ p ∈ toCylinder.O, ∃ (U : Set ChartPoint) (G : ChartPoint → Chart.Form ChartPoint),
    p ∈ U ∧ Chart.IsMetricOn G U ∧ EqOn G g (toCylinder.O ∩ U)
  frame : ∀ p ∈ toCylinder.O, ∃ e : Basis Slot ℝ ChartPoint,
    Observer.LorentzFrame (g p).toBilinForm e 0
  timelike : ∀ p ∈ toCylinder.O, g p timeAxis timeAxis < 0
  smoothT : ChartSmooth toCylinder.O T
  smoothn : ChartSmooth toCylinder.O n
  lapse : ∀ p ∈ toCylinder.O, 0 < n p
  unit : ∀ p ∈ toCylinder.O, g p (T p) (T p) = -1
  normal : ∀ p ∈ toCylinder.O, ∀ Y, g p (T p) Y = -n p * Y.1
  cone : ∀ p ∈ toCylinder.O, ‖p.2‖ = toCylinder.r p.1 →
    ∀ Y, causal (g p) (T p) Y → ‖Y.2‖ < speed * Y.1
  h : ChartSpace → ℝ
  smoothh : ContDiffOn ℝ ∞ h toCylinder.B
  rangeh : MapsTo h toCylinder.B toCylinder.J
  T₀ : ChartSpace → ChartPoint
  graph_unit : ∀ x ∈ toCylinder.B, g (h x,x) (T₀ x) (T₀ x) = -1
  graph_future : ∀ x ∈ toCylinder.B, g (h x,x) (T₀ x) (T (h x,x)) < 0
  graph_ortho : ∀ x ∈ toCylinder.B, ∀ v, g (h x,x) (T₀ x) (column (fderiv ℝ h x) v) = 0
  tilt : ℝ
  tilt_le : ∀ x ∈ toCylinder.B, -g (h x,x) (T (h x,x)) (T₀ x) ≤ tilt

namespace CutData

variable (R : CutData) {p : ChartPoint} {x : ChartSpace}

def graph (x : ChartSpace) := (R.h x,x)
def Γ := R.graph '' R.B
def Γc := R.graph '' R.core
def Ω := {p ∈ R.O | R.h p.2 ≤ p.1 ∧ ‖p.2‖ ≤ R.r p.1}
def untilTime (b : ℝ) := {p ∈ R.Ω | p.1 ≤ b}

def density := Region.metricWeight R.g
def leafDensity (p : ChartPoint) := areaWeight (R.g p) 0
def graphDensity (x : ChartSpace) := areaWeight (R.g (R.graph x)) (fderiv ℝ R.h x)

def dV : Measure ChartPoint :=
  (volume.restrict R.O).withDensity fun p => ENNReal.ofReal (R.density p)

def μ (s : ℝ) : Measure ChartSpace :=
  (volume.restrict R.B).withDensity fun x => ENNReal.ofReal (R.leafDensity (s,x))

def graphVolume : Measure ChartSpace :=
  (volume.restrict R.B).withDensity fun x => ENNReal.ofReal (R.graphDensity x)

def graphMeasure : Measure ChartPoint := R.graphVolume.map R.graph

theorem smoothg : ChartSmooth R.O R.g := by
  intro p hp
  obtain ⟨U,G,hu,hg,he⟩ := R.metric p hp
  exact ⟨G,U,hg.isOpen,hu,hg.smooth,he⟩

theorem symm (hp : p ∈ R.O) (X Y : ChartPoint) : R.g p X Y = R.g p Y X := by
  obtain ⟨U,G,hu,hg,he⟩ := R.metric p hp
  rw [← he ⟨hp,hu⟩,hg.symm p hu]

theorem invertible (hp : p ∈ R.O) : (R.g p).IsInvertible := by
  obtain ⟨U,G,hu,hg,he⟩ := R.metric p hp
  rw [← he ⟨hp,hu⟩]
  exact hg.invertible p hu

theorem graph_sub : MapsTo R.graph R.B R.O := fun _ h => ⟨h,R.rangeh h⟩
theorem graph_core : MapsTo R.graph R.core R.O := R.graph_sub.mono_left R.core_subset
theorem continuous_graph : ContinuousOn R.graph R.B :=
  R.smoothh.continuousOn.prodMk continuousOn_id

theorem graph_derivative (hx : x ∈ R.B) :
    fderiv ℝ R.graph x = column (fderiv ℝ R.h x) := by
  have hh := (R.smoothh.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  exact (hh.hasFDerivAt.prodMk (hasFDerivAt_id _)).fderiv

theorem graph_compact : IsCompact R.Γc :=
  (isCompact_closedBall _ _).image_of_continuousOn (R.continuous_graph.mono R.core_subset)

theorem core_of_mem (hp : p ∈ R.Ω) : p.2 ∈ R.core := by
  rw [Cylinder.core,mem_closedBall,dist_zero_right]
  exact hp.2.2.trans (R.r_le hp.1.2)

theorem compact : IsCompact R.Ω := by
  let K := R.J ×ˢ R.core
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : R.Ω = {p ∈ K | R.h p.2 ≤ p.1} ∩ {p | ‖p.2‖ ≤ R.r p.1} := by
    ext p
    exact ⟨fun h => ⟨⟨⟨h.1.2,R.core_of_mem h⟩,h.2.1⟩,h.2.2⟩,
      fun h => ⟨⟨R.core_subset h.1.1.2,h.1.1.1⟩,h.1.2,h.2⟩⟩
  have hh : ContinuousOn (fun p : ChartPoint => R.h p.2) K :=
    R.smoothh.continuousOn.comp continuous_snd.continuousOn (fun _ hp => R.core_subset hp.2)
  exact hk.of_isClosed_subset (by
    rw [he]
    exact (hk.isClosed.isClosed_le hh continuous_fst.continuousOn).inter
      (isClosed_le continuous_snd.norm (by unfold Cylinder.r; fun_prop)))
    (fun _ hp => ⟨hp.1.2,R.core_of_mem hp⟩)

theorem compact_prefix (b : ℝ) : IsCompact (R.untilTime b) :=
  R.compact.inter_right (isClosed_le continuous_fst continuous_const)

theorem density_pos (hp : p ∈ R.O) : 0 < R.density p :=
  Real.sqrt_pos.mpr (abs_pos.mpr (Chart.gram_det_ne_zero (R.invertible hp) Region.basis))

theorem smooth_density : ChartSmooth R.O R.density := by
  intro p hp
  obtain ⟨U,G,hu,hG,he⟩ := R.metric p hp
  refine ⟨Region.metricWeight G,U,hG.isOpen,hu,Region.weight_smooth hG,fun q hq => ?_⟩
  rw [Region.metricWeight,he hq]
  rfl

end CutData
end Curvature.ScalarRegion
