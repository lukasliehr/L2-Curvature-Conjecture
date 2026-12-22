import Curvature.Initial.HeatRecovery.Constants
import Curvature.Initial.NormalLapseEstimate

/-!
# Recovery of the spatial lapse on trial prefixes

Lemma `st:fd067-2:heat-q`. The two constants depend only on
the preparation and defect bounds. All eight norms concern
the same closed graph and the same differentiating interval.
The order-zero estimate and the differentiated normal estimate
are used at their common smallness threshold.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open NormalLapseEstimate (Defect)
attribute [local irreducible] NormalLapseEstimate.Defect
open Local (rotate)
variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem estimate (hCD : 1 ≤ CD) (hD : Defect b ε g' k' f' CD)
    (hs : d^2 * ε ≤ threshold C CD) :
    total b c' g' f' dt' ≤ ENNReal.ofReal (constant C CD * L d ε) :=
  apply_normal H hCD hs (NormalLapseEstimate.estimate H hCD hD (le_min_iff.mp hs).2)

omit H in
theorem uniform (C₀ CD : ℝ) (_h : 1 ≤ C₀) (hCD : 1 ≤ CD) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
      (h : TrialPrefix C₀ ε g k Q u b d), d^2 * ε ≤ τ →
      Defect b ε (rotate Q g) (rotate Q k) u.solution.f CD →
        total b h.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤
          ENNReal.ofReal (B * ((1+d^4*ε)*ε)) :=
  ⟨constant C₀ CD,constant_one _ _,threshold C₀ CD,threshold_mem _ hCD,
    fun h hs hD => estimate h hCD hD hs⟩

end Curvature.Initial.HeatRecovery
