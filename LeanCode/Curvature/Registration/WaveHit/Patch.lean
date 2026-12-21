import Curvature.Registration.WaveHit.Germ

/-!
# A wave chart in the original time orientation

For `st:fd217-1:wave-hit`, the ambient chart points to the past.
The height in the next structure is a function of the original time.
We use its closed strip to control continuous inverses, and remove
only the later cap when forming the open comparison domains.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "A" => 𝓘(ℝ,Target)

variable {E H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]

def strip (b : ℝ) : Set Temporal.Model := Icc 0 b ×ˢ ball 0 3

structure Patch (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (ι : N → M) (F : ℝ × N → M)
    (G : Target → Chart.Form Target) (χ : OpenPartialHomeomorph N X) (b : ℝ) where
  Y : M → Target
  W : Set M
  D : Temporal.Model → M
  f : ℝ → X → ℝ
  pos : 0 < b
  openSet : IsOpen W
  time : Continuous t
  smooth : ContMDiff I A ∞ Y
  extensions : HasChartExtensions I A Y
  inj : InjOn Y W
  inv : ∀ p ∈ W, (mvfderiv I Y p).IsInvertible
  metric : ∀ p ∈ W, ∀ u v, g p u v = G (Y p) (mvfderiv I Y p u) (mvfderiv I Y p v)
  future : ∀ p ∈ W, ∀ v, Timelike g v ∧ 0 < mvfderiv I t p v ↔
    G (Y p) (mvfderiv I Y p v) (mvfderiv I Y p v) < 0 ∧
    0 < G (Y p) (axis 0) (mvfderiv I Y p v)
  face : ∀ x, ι x ∈ W ↔ x ∈ χ.source ∧ χ x ∈ ball (0:X) 3
  initial : ∀ x, ι x ∈ W → t (ι x) = 0 ∧ Y (ι x) = point 0 (χ x) ∧
    pushedNormal I g t Y (ι x) = -axis 0
  continuous : ContinuousOn D (strip b)
  section_mem : ∀ v ∈ Icc 0 b, ∀ z ∈ ball (0:X) 3, D (v,z) ∈ W
  clock : ∀ v ∈ Icc 0 b, ∀ z ∈ ball (0:X) 3, t (D (v,z)) = v
  value : ∀ v ∈ Icc 0 b, ∀ z ∈ ball (0:X) 3, Y (D (v,z)) = point (f v z) z
  coordinates : ∀ p ∈ W, t p ∈ Icc 0 b ∧ spatial Y p ∈ ball (0:X) 3 ∧
    D (t p,spatial Y p) = p
  height : ∀ z ∈ ball (0:X) 3, ContinuousOn (fun v => f v z) (Icc 0 b) ∧
    StrictAntiOn (fun v => f v z) (Icc 0 b) ∧ f 0 z = 0 ∧
    ∀ v ∈ Icc 0 b, -2*v ≤ f v z
  slope : ∀ v ∈ Icc 0 b, ContDiffOn ℝ ∞ (f v) (ball 0 3) ∧
    ∀ z ∈ ball (0:X) 3, ‖fderiv ℝ (f v) z‖ ≤ 1/100
  center : ∀ x ∈ χ.source, χ x = 0 → ∀ v ∈ Icc 0 b,
    F (v,x) ∈ W ∧ ‖spatial Y (F (v,x))‖ < 2
  reach : ∀ s ∈ Icc 0 b, ∀ z : X, ‖z‖ < 2 → ∃ y,
    F (s,y) = D (s,z) ∧ ∀ v ∈ Icc 0 s, F (v,y) ∈ W ∧ ‖spatial Y (F (v,y))‖ < 5/2
  flow_time : ∀ v ∈ Icc 0 b, ∀ y, t (F (v,y)) = v
  origin : ∀ x, F (0,x) = ι x
  lapse_cont : ∀ x, ContinuousOn (fun v => lapse I g t (F (v,x))) (Icc 0 b)
  lapse_pos : ∀ p, 0 < lapse I g t p
  velocity : ∀ x, ∀ v ∈ Icc 0 b, F (v,x) ∈ W →
    ∃ S : Target, ‖S - axis 0‖ ≤ 1/100 ∧ HasDerivWithinAt (fun r => Y (F (r,x)))
      ((-lapse I g t (F (v,x))) • S) (Icc 0 b) v
  path : ∀ x, ContinuousOn (fun v => Y (F (v,x))) (Icc 0 b)

end Curvature.Registration.WaveHit
