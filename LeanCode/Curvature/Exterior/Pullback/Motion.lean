import Curvature.Exterior.Pullback.Regular
import Curvature.Exterior.Pullback.Matrix

/-!
# Velocity and Jacobian estimates on the label ball

For `st:fd094-1:pullback`, the velocity at order m uses the order-m
jets of the graph lapse and spatial normal. The Jacobian at order m
uses one further velocity derivative. Keep the two scales separate
so that the scalar estimate does not need this additional order.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Pullback

open Einstein (SpatialVector)
open Harmonic.MetricChange (jac)
open Optical.JetProducts (jet bilinear nonneg)
open Trajectory (slice outer)

variable {p : Parameters} {η τ M H t G L : ℝ} {f : Fields} {j m : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field}

def Motion (d : Comparison p η f j c τ M C) (Y : Trajectory.Field) (m : ℕ) (G L : ℝ) : Prop :=
  ∀ r ∈ Icc 0 (width f j), ∀ z ∈ outer,
    jet m (d.graphSpatial Y r) z ≤ G * f.enlarged η j ∧
    jet m (d.graphLapse Y r - 1) z ≤ L * (η^2 / radius j)

def velocityCost (m : ℕ) (G L : ℝ) :=
  2^m * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := SpatialVector)‖ * (L+1) * G

def pathCost (m : ℕ) (G L : ℝ) := Trajectory.bound (velocityCost m G L) m

def jacCost (m : ℕ) (G L : ℝ) := 3 * pathCost (m+1) G L

def defectCost (m : ℕ) (G L : ℝ) := 6 * Trajectory.jetCost (velocityCost (m+1) G L) (m+1)

theorem velocityCost_nonneg (m : ℕ) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    0 ≤ velocityCost m G L := by unfold velocityCost; positivity

theorem pathCost_one (m : ℕ) (G L : ℝ) : 1 ≤ pathCost m G L :=
  Trajectory.one_le_bound _ _

theorem defectCost_nonneg (m : ℕ) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    0 ≤ defectCost m G L :=
  mul_nonneg (by norm_num) (Trajectory.jetCost_nonneg _ (velocityCost_nonneg _ hG hL))

variable (h : Buffered d H Y) (hG : 0 ≤ G) (hL : 0 ≤ L)
include h hG hL

omit hG in
theorem velocity (hw : Motion d Y m G L) :
    ∀ r ∈ Icc 0 (width f j), ∀ z ∈ outer,
      jet m (slice (d.labelVelocity Y) r) z ≤ velocityCost m G L * f.enlarged η j := by
  intro r hr z hz
  have hn := isOpen_ball.mem_nhds (Comparison.graph_subset hz)
  have h₁ := (d.graphLapse_smooth h.inverse hr).contDiffAt hn
  have h₂ := (d.graphSpatial_smooth h.inverse hr).contDiffAt hn
  have he := (d.scales h).1.2
  obtain ⟨hb,hk⟩ := hw _ hr _ hz
  have hc : jet m (d.graphLapse Y r) z ≤ L+1 := by
    have hu : ContDiffAt ℝ ∞ (1 : SpatialVector → ℝ) z := contDiffAt_const
    have hh := Optical.JetProducts.add (u := d.graphLapse Y r - 1) (h₁.sub hu) hu m
    rw [sub_add_cancel,show jet m (1 : SpatialVector → ℝ) z = 1 from
      (SymbolJets.constant m (1:ℝ) z).trans norm_one] at hh
    exact hh.trans (add_le_add (hk.trans (mul_le_of_le_one_right hL he)) le_rfl)
  let A := ContinuousLinearMap.lsmul ℝ ℝ (E := SpatialVector)
  refine (bilinear A h₁ h₂ m).trans ?_
  rw [velocityCost,mul_assoc _ G]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hb nonneg (by positivity)

theorem path (hw : Motion d Y m G L) (ht : t ∈ Icc 0 (width f j))
    {y : SpatialVector} (hy : y ∈ Trajectory.inner) :
    jet m (slice d.projection t) y ≤ pathCost m G L :=
  (d.trajectory h).path_jet (velocityCost_nonneg _ hG hL) (d.scales h).2
    (velocity h hL hw) hy ht

theorem jacobian_bounds (hw : Motion d Y (m+1) G L) (ht : t ∈ Icc 0 (width f j))
    {y : SpatialVector} (hy : y ∈ Trajectory.inner) :
    jet m (jac (slice d.projection t)) y ≤ jacCost m G L ∧
    jet m (jac (slice d.projection t) - 1) y ≤ defectCost m G L * f.enlarged η j := by
  have hz := ((d.trajectory h).path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  refine ⟨jacobian hz (path h hG hL hw ht hy),?_⟩
  have ha := velocityCost_nonneg (m+1) hG hL
  have hp := (d.trajectory h).displacement ha (d.scales h).2 (velocity h hL hw) hy ht
  refine (jac_difference hz hp).trans ?_
  have h₀ := mul_nonneg (Trajectory.jetCost_nonneg (m+1) ha) (d.scales h).2.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.2.trans d.short) h₀)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold defectCost
  ring

end Curvature.Exterior.Pullback
