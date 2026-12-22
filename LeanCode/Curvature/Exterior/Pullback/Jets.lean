import Curvature.Exterior.Pullback.Motion

/-!
# Operator bounds in the normal labels

For `st:fd094-1:pullback`, each estimate is made on the open label
ball. The scalar uses only the trajectory at its own order. The
metric and second form each have two Jacobian factors, and use one
more velocity derivative.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Pullback

open Einstein (SpatialVector)
open Harmonic.MetricChange (jac smooth_jac)
open Optical.JetProducts (jet composition)
open Trajectory (slice outer)

variable {p : Parameters} {η τ M H t G L F : ℝ} {f : Fields} {j m : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field} {y : SpatialVector}

def Forms (d : Comparison p η f j c τ M C) (Y : Trajectory.Field) (m : ℕ) (F : ℝ) : Prop :=
  ∀ r ∈ Icc 0 (width f j), ∀ z ∈ outer,
    jet m (d.graphMetric Y r - 1) z ≤ F * f.enlarged η j ∧
    jet m (d.graphSecond Y r) z ≤ F * f.enlarged η j

def lapseCost (m : ℕ) (G L : ℝ) :=
  Optical.JetProducts.C m * pathCost m G L ^ m * L

def fieldCost (m : ℕ) (G L F : ℝ) :=
  Optical.JetProducts.C m * pathCost (m+1) G L ^ m * F

def secondCost (m : ℕ) (G L F : ℝ) :=
  pairCost m (jacCost m G L) * fieldCost m G L F

def metricCost (m : ℕ) (G L F : ℝ) :=
  secondCost m G L F + (productCost m * defectCost m G L * jacCost m G L + defectCost m G L)

variable (h : Buffered d H Y) (hG : 0 ≤ G) (hL : 0 ≤ L)
include h hG hL

theorem lapse_jet (hw : Motion d Y m G L) (ht : t ∈ Icc 0 (width f j))
    (hy : y ∈ Trajectory.inner) :
    jet m ((f.scaled (radius j) c).lapse t - 1) y ≤ lapseCost m G L * (η^2 / radius j) := by
  let Z := slice d.projection t
  have hz : Z y ∈ outer := d.projection_maps h ht hy
  have hZ : ContDiffAt ℝ ∞ Z y :=
    ((d.trajectory h).path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  have he : (f.scaled (radius j) c).lapse t - 1 =ᶠ[𝓝 y] (d.graphLapse Y t - 1) ∘ Z :=
    ((d.pull_lapse h ht).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).sub
      (EventuallyEq.rfl (f := (1 : SpatialVector → ℝ)))
  have hn : ContDiffAt ℝ ∞ (d.graphLapse Y t - 1) (Z y) :=
    ((d.graphLapse_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds
      (Comparison.graph_subset hz))).sub contDiffAt_const
  rw [Optical.JetProducts.congr he]
  exact (composition hn hZ (pathCost_one m G L)
    (path h hG hL hw ht hy) (hw _ ht _ hz).2).trans_eq (mul_assoc _ L _).symm

theorem field_jet (hw : Motion d Y (m+1) G L) (ht : t ∈ Icc 0 (width f j))
    (hy : y ∈ Trajectory.inner) {A : Array}
    (hs : ContDiffAt ℝ ∞ A (d.projection (t,y)))
    (ha : jet m A (d.projection (t,y)) ≤ F * f.enlarged η j) :
    jet m (A ∘ slice d.projection t) y ≤ fieldCost m G L F * f.enlarged η j := by
  have hZ := ((d.trajectory h).path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  have hb := (Optical.JetProducts.mono (Nat.le_succ m)).trans (path h hG hL hw ht hy)
  exact (composition (u := slice d.projection t) (x := y) hs hZ
    (pathCost_one (m+1) G L) hb ha).trans_eq (mul_assoc _ F _).symm

theorem metric_jet (hw : Motion d Y (m+1) G L) (hf : Forms d Y m F)
    (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ Trajectory.inner) :
    jet m ((f.scaled (radius j) c).spatial t - 1) y ≤ metricCost m G L F * f.enlarged η j := by
  let Z := slice d.projection t
  let A := d.graphMetric Y t ∘ Z
  have hz : Z y ∈ outer := d.projection_maps h ht hy
  have hZ := (d.trajectory h).path_smooth ht
  have hJ := (smooth_jac isOpen_ball hZ).contDiffAt (isOpen_ball.mem_nhds hy)
  have ha := (GraphJets.induced_smooth h ht).contDiffAt (isOpen_ball.mem_nhds
    (Comparison.graph_subset hz))
  have hA : ContDiffAt ℝ ∞ A y := ha.comp y (hZ.contDiffAt (isOpen_ball.mem_nhds hy))
  have hK : jet m (A - 1) y ≤ fieldCost m G L F * f.enlarged η j :=
    field_jet h hG hL hw ht hy (A := d.graphMetric Y t - 1)
      (ha.sub contDiffAt_const) (hf _ ht _ hz).1
  have he : (f.scaled (radius j) c).spatial t - 1 =ᶠ[𝓝 y] pull (jac Z) A - 1 :=
    ((d.pull_metric h ht).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).sub EventuallyEq.rfl
  obtain ⟨hb,hd⟩ := jacobian_bounds h hG hL hw ht hy
  rw [Optical.JetProducts.congr he]
  refine (pull_defect hJ hA hb hd hK).trans_eq ?_
  unfold metricCost secondCost
  ring

theorem second_jet (hw : Motion d Y (m+1) G L) (hf : Forms d Y m F)
    (ht : t ∈ Icc 0 (width f j)) (hy : y ∈ Trajectory.inner) :
    jet m ((f.scaled (radius j) c).k t) y ≤ secondCost m G L F * f.enlarged η j := by
  let Z := slice d.projection t
  let A := d.graphSecond Y t ∘ Z
  have hz : Z y ∈ outer := d.projection_maps h ht hy
  have hZ := (d.trajectory h).path_smooth ht
  have hJ := (smooth_jac isOpen_ball hZ).contDiffAt (isOpen_ball.mem_nhds hy)
  have ha := (GraphFields.Second.graph_smooth h ht).contDiffAt (isOpen_ball.mem_nhds
    (Comparison.graph_subset hz))
  have hA : ContDiffAt ℝ ∞ A y := ha.comp y (hZ.contDiffAt (isOpen_ball.mem_nhds hy))
  have hK := field_jet h hG hL hw ht hy ha (hf _ ht _ hz).2
  have he : (f.scaled (radius j) c).k t =ᶠ[𝓝 y] pull (jac Z) A :=
    (d.pull_second h ht).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  rw [Optical.JetProducts.congr he]
  exact (pull_bound hJ hA (jacobian_bounds h hG hL hw ht hy).1 hK).trans_eq
    (mul_assoc _ _ _).symm

end Curvature.Exterior.Pullback
