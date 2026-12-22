import Curvature.Initial.CompactPair.Absolute
import Curvature.Initial.RadialPlancherel

/-!
# Radial representatives for a separated row

For `st:fd084-1:integrate-row`, the scalar oscillatory profile
has no Fourier normalization. The factor 1/r in each input is
part of the representative before applying polar substitution.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def multiplier : RadialPlancherel.Multiplier := fun r => (r.val : ℂ)⁻¹

section Side
variable {A : Caps} (D : Side A) (f : D.inputs)

def quotient (ξ : Space) := D.rep f ξ / (‖ξ‖:ℂ)

def exceptional := RadialPlancherel.Z multiplier (D.rep f)
def profile := RadialPlancherel.profile multiplier (D.rep f)
def b (w : Sphere) := ((exceptional D f)ᶜ.indicator
  (fun w => √(RadialPlancherel.energy multiplier (D.rep f) w).toReal)) w

def pulse (u : Seed) (x ξ : Space) := D.rep f ξ / (‖ξ‖:ℂ) * wave u x ξ
def ray (u : Seed) (x : Space) (w : Sphere) := profile D f w (u (x,w))

end Side

variable (P : Pair) (f : P.pair.left.inputs) (g : P.pair.right.inputs)
    {M : Coefficient}
local notation "L" => P.pair.left
local notation "R" => P.pair.right
local notation "μ" => P.G.volumeG
local notation "U" => P.G.u


def left (M : Coefficient) (z : Sphere) :=
  ∫ x, star (ray R g U x z) * (∫ ξ in (L).spectral,
    pulse L f U x ξ * M x (unit ξ) z) ∂μ

def right (M : Coefficient) (w : Sphere) :=
  ∫ x, ray L f U x w * (∫ ξ in (R).spectral,
    star (pulse R g U x ξ) * M x w (unit ξ)) ∂μ

def both (M : Coefficient) (w z : Sphere) :=
  ∫ x, (ray L f U x w * star (ray R g U x z)) * M x w z ∂μ

end Curvature.Initial.RowRadial
