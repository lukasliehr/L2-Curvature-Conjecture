import Curvature.Graph.Coefficients.Spatial
import Curvature.Graph.CoefficientFormula.Smooth
import Curvature.Graph.CoefficientFormula.Fields
import Curvature.Graph.Coefficients.Rate

/-!
# Time derivatives of the lower order coefficient

A single time derivative gains either a full second jet or a second
factor from the first jet. Taking the derivatives jointly in time
and slope afterwards preserves this bound. This distinction is
essential for the weighted L² and L⁶ estimates in the graph map.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
open Einstein (Sym)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (Jet)
local notation "I" => 𝓘(ℝ,X)

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

namespace Sample

open scoped Curvature.Graph.CoefficientFormula
open CoefficientFormula (leading lower)

def principal (s : Sample.{u,v} Z B m) := leading s.out s.label s.chart s.x
def remainder (s : Sample.{u,v} Z B m) := lower s.out s.label s.chart s.x
def connection (s : Sample.{u,v} Z B m) (z : Point) :=
  CoefficientFormula.B (s.jet z) (s.curvature z.1)
def drift (s : Sample.{u,v} Z B m) (z : Point) := CoefficientFormula.C (s.jet z) (s.first z)

theorem principal_control : JetBound m (base : Sample.{u,v} Z B m → Point) (fun _ => 1) principal :=
  (evaluate CoefficientFormula.A_smooth).lower (Nat.le_succ m)

theorem connection_control : JetBound m (base : Sample.{u,v} Z B m → Point) H connection :=
  ((evaluate CoefficientFormula.B_smooth).lower (Nat.le_succ m)).act curvature_jets

theorem drift_control : JetBound m (base : Sample.{u,v} Z B m → Point) D drift :=
  ((evaluate CoefficientFormula.C_smooth).lower (Nat.le_succ m)).act first_jets

theorem remainder_control : JetBound m (base : Sample.{u,v} Z B m → Point) D remainder :=
  (connection_control.mono H_to_D).add drift_control

theorem drift_time :
    JetBound (m-1) (base : Sample.{u,v} Z B m → Point) H (fun s z => fderiv ℝ s.drift z rate) := by
  have hc := (compact_jet CoefficientFormula.C_smooth (m+1)).time_comp
    (jet_jets.lower (Nat.le_succ m)) rate (jet_rate.{u,v} (Z := Z) (B := B) (m := m))
  exact ((evaluate CoefficientFormula.C_smooth).lower (by omega : m-1 ≤ m+1)).time_act
    (first_jets.lower (by omega : m-1 ≤ m)) rate (hc.lower (by omega : m-1 ≤ m))
    first_time (show 0 ≤ 2 * (1 + |Envelopes.pointCost Z B m|) by positivity) D_sq

theorem lower_time (hm : 1 ≤ m) :
    JetBound (m-1) (base : Sample.{u,v} Z B m → Point) H (fun s z => fderiv ℝ s.remainder z rate) := by
  have hc := ((connection_control.{u,v} (Z := Z) (B := B) (m := m)).lower (by omega : m-1+1 ≤ m)).derivative.const_apply rate
  refine (hc.add drift_time).congr fun s => ?_
  filter_upwards [((connection_control.smooth s).of_le (JetBound.finite 1)).eventually (by simp),
    ((drift_control.smooth s).of_le (JetBound.finite 1)).eventually (by simp)] with z hu hv
  have he := ((hu.differentiableAt (by simp)).hasFDerivAt.add
    (hv.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact (DFunLike.congr_fun he rate).symm

end Sample
end Curvature.Graph.Coefficients
