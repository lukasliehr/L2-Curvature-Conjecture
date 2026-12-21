import Curvature.Bel.Region.Graph
import Curvature.Bel.Conventions
import Curvature.Einstein.Spacetime

/-!
# Comparison region data

Definition 19.37 (`st:fd021-1:region`). The time orientation is specified
by the smooth unit timelike field T. Metric germs are vacuum at the
given point only. In particular no extension is required to remain
vacuum past a cap. All data are functions on coordinate space with
their hypotheses restricted to the original chart.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region

/-- Coordinate axes with time at index zero. -/
def basis : Basis Slot ℝ ChartPoint := Bel.basis.map Einstein.spacetime.symm.toLinearEquiv

theorem basis_zero : basis 0 = (1,0) := by
  apply Einstein.spacetime.injective
  change Einstein.spacetime (Einstein.spacetime.symm (Bel.basis 0)) = _
  rw [Einstein.spacetime.apply_symm_apply,Einstein.spacetime_time]
  simp [Bel.basis,Sobolev.axis]

theorem basis_succ (i : Spatial) : basis i.succ = (0,Sobolev.axis i) := by
  apply Einstein.spacetime.injective
  change Einstein.spacetime (Einstein.spacetime.symm (Bel.basis i.succ)) = _
  rw [Einstein.spacetime.apply_symm_apply,Einstein.spacetime_space]
  simp [Bel.basis,Sobolev.axis]

/-- Christoffel coefficients evaluated with the derivatives from the
allowed side. -/
def connection (O : Set ChartPoint) (g : ChartPoint → Chart.Form ChartPoint)
    (p X Y : ChartPoint) : ChartPoint :=
  (g p).inverse (Chart.koszul (fderivWithin ℝ g O p) X Y)

def D (O : Set ChartPoint) (g : ChartPoint → Chart.Form ChartPoint)
    (Y : ChartPoint → ChartPoint) (p X : ChartPoint) : ChartPoint :=
  fderivWithin ℝ Y O p X + connection O g p X (Y p)

def second (O : Set ChartPoint) (g : ChartPoint → Chart.Form ChartPoint)
    (T : ChartPoint → ChartPoint) (p X Y : ChartPoint) : ℝ :=
  -g p (D O g T p X) Y

def sideGradient (S : Shape) (g : ChartPoint → Chart.Form ChartPoint)
    (p : ChartPoint) : ChartPoint :=
  (g p).inverse (fderiv ℝ S.sideFunction p)

end Region

structure Region extends Region.Shape where
  openW : IsOpen W
  height_smooth : ContDiffOn ℝ ∞ height toShape.projection
  compact : IsCompact toShape.omega
  g : ChartPoint → Chart.Form ChartPoint
  T : ChartPoint → ChartPoint
  n : ChartPoint → ℝ
  metric : ∀ p ∈ toShape.O, ∃ (U : Set ChartPoint) (G : ChartPoint → Chart.Form ChartPoint),
    p ∈ U ∧ Chart.IsMetricOn G U ∧ EqOn G g (toShape.O ∩ U) ∧ Chart.ricci G p = 0
  frame : ∀ p ∈ toShape.O, ∃ e : Basis Slot ℝ ChartPoint,
    Observer.LorentzFrame (g p).toBilinForm e 0
  time_timelike : ∀ p ∈ toShape.O, g p (1,0) (1,0) < 0
  smoothT : ChartSmooth toShape.O T
  smoothn : ChartSmooth toShape.O n
  lapse : ∀ p ∈ toShape.O, n p ∈ Ioc (0:ℝ) 2
  unit : ∀ p ∈ toShape.O, g p (T p) (T p) = -1
  normal : ∀ p ∈ toShape.O, ∀ X, g p (T p) X = -n p * X.1
  maximal : ∀ p ∈ toShape.O, ∀ e : Basis Slot ℝ ChartPoint,
    Observer.LorentzFrame (g p).toBilinForm e 0 → e 0 = T p →
      ∑ i : Spatial, Region.second toShape.O g T p (e i.succ) (e i.succ) = 0
  graph : Region.Graph g T
  graph_subset : graph.points ⊆ toShape.O
  initial_subset : toShape.initial ⊆ graph.points
  initial_strict : relative = true → ∀ p ∈ toShape.initial, p.1 < final
  side_nonzero : ∀ p ∈ toShape.side, p.2 ≠ 0
  side_timelike : ∀ p ∈ toShape.side,
    g p (Region.sideGradient toShape g p) (Region.sideGradient toShape g p) < 0
  side_future : ∀ p ∈ toShape.side, g p (Region.sideGradient toShape g p) (T p) < 0

namespace Region

variable (R : Region) {p : ChartPoint}

theorem unique : UniqueDiffOn ℝ R.O := R.toShape.unique R.openW

theorem smoothg : ChartSmooth R.O R.g := by
  intro p hp
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  exact ⟨G,U,hg.isOpen,hu,hg.smooth,he⟩

theorem symm (hp : p ∈ R.O) (X Y : ChartPoint) : R.g p X Y = R.g p Y X := by
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  rw [← he ⟨hp,hu⟩,hg.symm p hu]

theorem invertible (hp : p ∈ R.O) : (R.g p).IsInvertible := by
  obtain ⟨U,G,hu,hg,he,_⟩ := R.metric p hp
  rw [← he ⟨hp,hu⟩]
  exact hg.invertible p hu

theorem ortho_positive (hp : p ∈ R.O) {X : ChartPoint} (hx : R.g p X (R.T p) = 0)
    (hn : X ≠ 0) : 0 < R.g p X X := by
  obtain ⟨b,hb⟩ := R.frame p hp
  have hh := hb.observer_pos (R.symm hp) (R.unit p hp) hn
  simpa only [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,hx,mul_zero,add_zero] using hh

theorem spatial_positive (hp : p ∈ R.O) {X : ChartPoint} (ht : X.1 = 0)
    (hn : X ≠ 0) : 0 < R.g p X X := by
  refine R.ortho_positive hp ?_ hn
  rw [R.symm hp,R.normal p hp,ht,mul_zero]

theorem spatial_iff (hp : p ∈ R.O) (X : ChartPoint) :
    R.g p (R.T p) X = 0 ↔ X.1 = 0 := by
  rw [R.normal p hp]
  simp [(R.lapse p hp).1.ne']

theorem initial_compact : IsCompact R.initial :=
  R.toShape.initial_compact R.compact R.height_smooth

def T₀ : ChartPoint → ChartPoint := R.graph.normal

def initialMeasure : Measure ChartPoint := R.graph.measure.restrict R.initial

def density (p : ChartPoint) : ℝ := Real.sqrt |(Chart.gram (R.g p) basis).det|

def volumeMeasure : Measure ChartPoint :=
  ((MeasureTheory.volume : Measure ChartPoint).restrict R.O).withDensity
    (fun p => ENNReal.ofReal (R.density p))

def leafDensity (p : ChartPoint) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Spatial => R.g p (basis i.succ) (basis j.succ)).det

def leafMeasure (t : ℝ) : Measure ChartPoint :=
  ((MeasureTheory.volume.restrict (R.spatialSlice t)).withDensity
    (fun x => ENNReal.ofReal (R.leafDensity (t,x)))).map (fun x => (t,x))

/-- The selected component of the causal cone in chart coordinates. -/
def futureCausal (p X : ChartPoint) : Prop :=
  X ≠ 0 ∧ R.g p X X ≤ 0 ∧ R.g p X (R.T p) < 0

def k (p X Y : ChartPoint) := second R.O R.g R.T p X Y

end Region
end Curvature.Bel
