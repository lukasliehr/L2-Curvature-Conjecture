import Curvature.Graph.Intrinsic.Geometry.Control
import Curvature.Graph.Intrinsic.Geometry.Distance

/-!
# Completeness of the induced metric

Compare the moving product metric with the initial metric using
the same time at each label. The three-quarter lower bound for
the graph form gives the loss in the reverse distance comparison.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working extended)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

private theorem sandwich {a C t x y z : ℝ} (hc : 0 ≤ C) (ht : |t| ≤ a) (hx : 0 ≤ x)
    (hy : Real.exp (-(C * |t|)) * x ≤ y ∧ y ≤ Real.exp (C * |t|) * x)
    (hz : 3/4 * y ≤ z ∧ z ≤ y) :
    x ≤ (4/3 * Real.exp (C*a)) * z ∧ z ≤ Real.exp (C*a) * x := by
  have he := mul_le_mul_of_nonneg_left ht hc
  have hl := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg he)) hx).trans hy.1
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hl
  refine ⟨hl.trans ?_,hz.2.trans (hy.2.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) hx))⟩
  rw [mul_comm (4/3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hz.1]) (Real.exp_pos _).le

open WaveAtlas (Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (gramBound graphForm baseMetric ν)
open scoped Curvature.NormalFoliation
local notation "A₄" => 𝓘(ℝ,ℝ × X)
variable [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {J : TopologicalSpace.Opens ℝ} {f : J × Y → Z.params.interval}
    (h : Clock.Ordered X f) (s : J)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable
    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)

    (hA : IsRiemannian I (inducedField I A₄ (graph f s) (O.collar α).d.metric))

include h ht hp

theorem metric_pair (y : Y) (v : TangentSpace I y) :
    let G := inducedField I A₄ (graph f s) (O.collar α).d.metric
    P.g α y v v ≤ (4/3 * Real.exp (Z.c.C * Z.c.a)) * G y v v ∧
      G y v v ≤ Real.exp (Z.c.C * Z.c.a) * P.g α y v v := by
  have hn : 0 ≤ P.g α y v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((P.metric α).positive y v hv).le
  exact sandwich (zero_le_one.trans Z.c.C_ge) (abs_lt.mpr (Strip.time_mem Z (ht y))).le hn
    ((O.collar α).comparison (f (s,y)) y v) (comparison O α h s ht hp y v)

theorem distance_pair (x y : Y) :
    (P.metric α).edist x y ≤ ENNReal.ofReal (√(4/3 * Real.exp (Z.c.C * Z.c.a))) * hA.edist x y ∧
      hA.edist x y ≤ ENNReal.ofReal (√(Real.exp (Z.c.C * Z.c.a))) * (P.metric α).edist x y :=
  ⟨distance_bound _ _ (by positivity) (fun y v => (metric_pair O α h s ht hp y v).1) x y,
    distance_bound _ _ (by positivity) (fun y v => (metric_pair O α h s ht hp y v).2) x y⟩

theorem complete : hA.LengthComplete :=
  complete_of_comparison (P.metric α) hA (K := 4/3 * Real.exp (Z.c.C * Z.c.a))
    (by positivity) (fun y v => (metric_pair O α h s ht hp y v).1) (P.complete α)

end Curvature.Graph.Intrinsic.Geometry
