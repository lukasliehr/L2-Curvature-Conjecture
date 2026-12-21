import Curvature.Initial.ForcedStrip.LapseVariation
import Curvature.Initial.ForcedStrip.VectorTrace.Basic

/-!
# Terms of the first lapse forcing

For `st:initial-angular:r-forcing`, J contains the differentiated
angular sources and P the remaining products. The tensor in J uses
the original strip covariant derivative and the ambient Ricci form.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Δ" => F.laplaceP g w
local notation "Dₙ" => F.nScalar g w
local notation "E" => F.laplaceP g w (F.a g w)
local notation "L" => (fun y => (F.a g w y)⁻¹)

def combined (x : Ambient) : Chart.Form Ambient :=
  covTwo (F.tensorN g w (kArray k) x) + Chart.ricci (field g) x

def h (x : Ambient) := form (g x) (W x) (p x)

def J (x : Ambient) :=
  -2 * (a x)⁻¹ * fderivWithin ℝ q (F.S w) x (W x) +
  fderivWithin ℝ (F.kNN g k w) (F.S w) x (W x) + 2 * combined F g k w x (N x) (W x)

def P (x : Ambient) :=
  -h F g w d x + 2 * (a x)⁻¹ * F.theta g w x (W x) (p x) -
  (a x)⁻¹ * F.H₁ w g d x * q x - (a x)⁻¹ * F.H g w x * h F g w d x +
  2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x +
  2 * form (k x) (F.alpha g w x) (W x) + 2 * form (k x) (N x) (U x)

/-- A applied to the tangential gradient on the actual leaf. -/
def flux (f : Ambient → ℝ) (x : Ambient) :=
  (a x * F.H g w x) • F.dP g w f x -
    (2:ℝ) • (a x • F.shape g w x (F.dP g w f x))

end Curvature.Initial.ForcedStrip.Forcing
