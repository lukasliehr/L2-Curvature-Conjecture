import Curvature.Initial.ScaledDirections.Basic
import Curvature.Initial.TangentialAdjoints
import Curvature.Initial.StructuredSymbol.Pair
import Curvature.Geometry.DifferentialBianchi.Lower

/-!
# Data for coefficient rows on a separated cap pair

Definition `st:fd084-1:rows`. Algebraic identities will hold for every
point of the common open set. This permits a single list of rows
before fixing the cap pair, the symbols, the frequencies or the point.
The second symbol is conjugated when inserting the smooth cap data.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.Rows

open Parabolic.Graph (Ambient)
open Angular (Sphere)
open RicciCoordinates (axis)

inductive Side | left | right deriving DecidableEq, Fintype
inductive Kind | geo | sym deriving DecidableEq, Fintype
open Side Kind

structure Input where
  M : Double.Metric
  D : Double.Data M
  center : Double.Phase M
  d : ℝ
  pos : 0 < d
  le : d ≤ 2
  symbol : Side → Ambient → ℂ
  regular : ∀ s, ContDiffOn ℝ 2 (symbol s) M.Ω

structure Point extends Input where
  x : Ambient
  mem : x ∈ D.U

abbrev Value := Point → ℂ
abbrev Family (E : Type) := Input → Ambient → E

namespace Input
variable (a : Input)

def phase : Side → Double.Phase a.M
  | left => a.D.first
  | right => a.D.second

def scalar (s : Side) : Kind → Ambient → ℂ
  | geo => fun x => ((a.phase s).logA x : ℂ)
  | sym => a.symbol s

def difference : Side → Ambient → Chart.Form Ambient
  | left => fun x => -(a.d⁻¹ • (a.D.first.theta x - a.center.theta x))
  | right => fun x => a.d⁻¹ • (a.D.second.theta x - a.center.theta x)

def form (s : Side) (divided : Bool) : Ambient → Chart.Form Ambient :=
  if divided then a.difference s else (a.phase s).theta

def direction : Side → Ambient → Ambient
  | left => a.D.U₁ a.d
  | right => a.D.U₂ a.d

def amplitude := a.symbol left * a.symbol right
def divergence := a.D.adjoint₂ (a.D.adjoint₁ a.amplitude)
def prefactor (x : Ambient) : ℂ := (a.D.first.a x * a.D.second.a x * a.d⁻¹^2 : ℝ)

theorem T_split (x : Ambient) :
    a.D.T a.d x = a.difference left x + a.difference right x := a.D.T_split a.d x a.center

end Input

def onCaps (P : StructuredSymbol.Pair) (w z : Sphere) {l₁ l₂ : ℝ}
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) : Input where
  M := P.G.metric
  D := P.G.pair w z l₁ l₂ h₁ h₂
  center := P.G.phase P.pair.left.center
  d := P.d
  pos := P.d_pos
  le := P.d_le
  symbol
    | left => fun x => P.b.value (x,w)
    | right => fun x => star (P.c.value (x,z))
  regular s := by
    cases s
    · exact (P.b.value_spatial w).contDiffOn
    · exact (Complex.conjCLE.contDiff.comp (P.c.value_spatial z)).contDiffOn

def atCaps (P : StructuredSymbol.Pair) {w z : Sphere}
    (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (x : Ambient) : Point where
  toInput := onCaps P w z h₁ h₂
  x := x
  mem := ⟨mem_univ _,P.h_pos hw hz x⟩

theorem onCaps_amplitude (P : StructuredSymbol.Pair) (w z : Sphere)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (x : Ambient) :
    (onCaps P w z h₁ h₂).amplitude x = P.b.value (x,w) * star (P.c.value (x,z)) := rfl

end Curvature.Initial.Rows
