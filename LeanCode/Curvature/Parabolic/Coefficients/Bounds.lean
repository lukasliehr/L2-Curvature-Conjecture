import Curvature.Parabolic.Coefficients.Slice
import Curvature.Parabolic.Coefficients.Time
import Curvature.Parabolic.Composition.Jet
import Curvature.Parabolic.EnergySpace

/-!
# Analytic input for the graph contraction

Proposition `sc:parabolic:geometric-reduction`. The bound on the matrix
is needed only at small slopes. The spatial centre need not be zero.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

def lap : H 6 →L[ℝ] H 4 :=
  (realLaplace 4 2 ℝ).comp (realLower (by norm_num : (4:ℝ)+2 ≤ 6) 2 ℝ)

def trace5 : H 6 →L[ℝ] H 5 := realLower (by norm_num : (5:ℝ) ≤ 6) 2 ℝ

def Q : H 5 →L[ℝ] H4 Z := jetOf (by norm_num : (4:ℝ)+1 ≤ 5)

structure Bounds (a : Domain → Mat) (b : Domain → ℝ) (y₀ : X) (r : ℝ)
    (v : H 6) (K η G : ℝ) : Prop extends Data a b y₀ r where
  hK : ‖v‖ ≤ K
  hη : 0 < η
  hG : 0 ≤ G
  hΓ : Γ a b (ρ K) ≤ ENNReal.ofReal G
  hslope : ∀ x, ‖slope (rep (Q (trace5 v)) x)‖ ≤ η
  hmat : ∀ t y z, ‖slope z‖ ≤ 2 * η → ‖a (t,y,z)‖ ≤ δ₀

theorem lap_bound (v : H 6) : ‖lap v‖ ≤ ‖v‖ :=
  (realLaplace_norm_le 4 _).trans (realLower_norm _ v)

end Curvature.Parabolic.Coefficients
