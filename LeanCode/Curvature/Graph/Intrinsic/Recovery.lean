import Curvature.Graph.Intrinsic.Recovery.Cost
import Curvature.Graph.Intrinsic.Recovery.Solution

/-!
# Uniform intrinsic sizes in the original labels

Theorem `st:a15-induced:persistence`. The manifold of the
maximal datum is the initial label manifold. Its metric and
second form are the actual fields induced by the embedded graph.
The constant is uniform across the solutions and times.
-/

open Set Filter MeasureTheory IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Ordered (Parameters Solution graphInterval T abs_lt_aG)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "o₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [mY : MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : Layout Y r R n}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {A : Type u} {P : Input L A Λ M B}
    {p : Parameters Z} {O : Output Z P} {α : A} (s : Solution p O α)
    (t : graphInterval (T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ)


theorem second_finite :
    let H := maximal_solution s t
    H.spatial.tensorLp o₀ 2 univ H.kTensor < ⊤ := by
  intro H
  have hh (i : Strip.Index Z) :
      eLpNorm (second O α i (Intrinsic.read s.graph t (Labels.label Z.selection i))) 2
        (Labels.patch Z.selection i).μ ≤ secondCost p B := by
    rw [solution_read]
    exact (bounds s (abs_lt_aG t) i 0).1
  exact (k_integral O α s.clock.1 s.clock.2 t (s.height_time t) (fun i _ => s.height_slope t i)
    H hh).trans_lt (transferCost_finite _ _ _ (secondCost_finite p B))

theorem observer_le (j : ℕ) :
    (maximal_solution s t).WSize o₀ j 2 ≤ observerCost Z B j := by
  apply W_integral O α s.clock.1 s.clock.2 t (s.height_time t) (fun i _ => s.height_slope t i)
    (maximal_solution s t) j (C := ambientCost Z B j)
  intro i
  rw [solution_read]
  exact (bounds s (abs_lt_aG t) i j).2.1

theorem persistence (q : ℕ) :
    (⨆ y, ENNReal.ofReal ((maximal_solution s t).kLength y)) + (datum s t).P q ≤
      ENNReal.ofReal (sizeCost Z B q) := by
  have he : mY = borel Y := BorelSpace.measurable_eq
  subst mY
  letI : MeasurableSpace Y := borel Y
  exact recover (maximal_solution s t) (s.uniform_geometry t).1 (s.uniform_geometry t).2.1
    (lower_positive Z) (s.uniform_geometry t).2.2 (second_finite s t) (observerCost Z B)
    (observerCost_finite Z B) (observer_le s t) q

theorem past (y : Y) :
    let H := (O.collar α).d
    let x := graph s.graph t y
    clockSquare A₄ H.metric s.clock.1.theta x < 0 ∧
      H.orientation.future x (-Curvature.gradient A₄ H.metric s.clock.1.theta x) :=
  let ht := s.clock.1.past (O.collar α).d s.clock.2 _ (in_image (f := s.graph) t y)
  ⟨ht.1,ht.2.2⟩

end Curvature.Graph.Intrinsic
