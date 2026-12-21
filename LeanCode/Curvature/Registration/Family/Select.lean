import Curvature.Registration.Family.Cap
import Curvature.Registration.Family.Matching
import Curvature.Registration.Family.Physical
import Curvature.Registration.Family.Radii
import Curvature.Registration.Strip

/-!
# Simultaneous selection of terminal caps and matching strips

For Theorem 125.13 the centre is selected on the original leaf.
The two signs of the reference are taken from the same signed input.
The geometric strip uses exactly the terminal member of this pair.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.Family

open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData)
open Terminal.Cap (Patch)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} (A : SignedReference s cStar Cext M η)
    {q : W.Original W.b} {y : ChartAt W} {Z : ReferenceData s}

attribute [local instance] Temporal.Space.leaf_countable

def select (hr : W.r ≤ physicalRadius K W.window.curvature.positive η)
    (H : Patch s cStar η (W.dev.datum W.b) q W.harmonicScale y Z) : Cap W A q y where
  data := Z
  weighted := H.weighted
  target := (closedBall_subset_closedBall (by norm_num : (4:ℝ) ≤ 40)).trans H.chart.target
  harmonic := H.harmonic
  comparison := fun x hx => H.chart.comparison x (ball_subset_ball (by norm_num : (4:ℝ) ≤ 40) hx)
  small := by
    have hh := A.size.1
    refine (add_le_add H.small (W.ambientSize_le hh hr y 4)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  input_first := fun x _ => congrFun H.input_metric x
  input_second := fun x _ => congrFun H.input_second x
  matching := W.matching H (A.pair Z H.weighted).minus (A.pair_valid _ _).2

variable {p : FamilyParameters} {A : SignedReference s cStar Cext p.M η}

theorem Cap.strip (H : Cap W A q y) (hη : η ≤ p.threshold) (hd : W.d ≤ p.c)
    (hr : W.r ≤ physicalRadius K W.window.curvature.positive η) :
    Nonempty (StripData W p H.data H.B q H.ψ) :=
  registered_strip p H.pair H.valid (p.sizes ⟨A.size.1,hη⟩).1 hd
    (W.shiftedBounds A.size.1 hr) H.matching

end Curvature.Registration.Family
