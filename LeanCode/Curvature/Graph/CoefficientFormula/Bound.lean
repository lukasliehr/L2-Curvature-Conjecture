import Curvature.Graph.CoefficientFormula.Size
import Curvature.Graph.SpatialFlow.Bounds

/-!
# Untraced bounds on every extended label patch

For `st:fd030-3:coefficients`, the norms of the first wave
derivative and normalized second spatial derivative have distinct
bounds. Only the latter costs a second jet or two first jets.
The constant is chosen independently of every higher budget.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512

def cost (Z : Plan L Λ M) :=
  boundFactor Z * (4 + SpatialFlow.cost Z * Strip.width Z)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem cost_one (Z : Plan L Λ M) : 1 ≤ cost Z := by
  refine one_le_mul_of_one_le_of_one_le (factor_one Z) ?_
  linarith [mul_nonneg (SpatialFlow.cost_nonneg Z) (Strip.positive Z).le]

theorem secondForm_bound {x : X} {p : Slope} (ht : t ∈ Strip.times Z)
    (hx : x ∈ Labels.extended Z.selection i) (hp : ‖p‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (H : Hess) :
    ‖secondForm (metric O α i) (path O α i) (t,x) p H‖ ≤
      cost Z * (‖hessianArray H‖ + Strip.maximum O α i 1 x +
        Strip.maximum O α i 1 x ^ 2 + Strip.maximum O α i 2 x) := by
  let c := FirstJets.entry O α i (t,x) p
  let u := SpatialFlow.R O α i (t,x)
  let m := one O α i (t,x)
  have he : ‖untraced c (H,u,m)‖ ≤ boundFactor Z * ‖((H,u,m) : Raw)‖ :=
    (uniform (FirstJets.isCompact_compactSet Z.c.C_ge Z.c.a)
      (FirstJets.compactSet_good Z.c.C_ge Z.c.a)).choose_spec.2 c
        (FirstJets.entry_mem O α i ht hx hp) (H,u,m)
  rw [secondForm_eq O α i (Strip.time_flow Z ht),cost,mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (factor_one Z)))
  refine (raw_le H u m).trans ?_
  refine (add_le_add (add_le_add (hessian_le H) (SpatialFlow.R_bound O α i ht x))
    (SpatialFlow.first_bound O α i ht x)).trans ?_
  have h₁ := Strip.maximum_nonneg O α i 1 x
  have h₂ := Strip.maximum_nonneg O α i 2 x
  have hd := mul_nonneg (SpatialFlow.cost_nonneg Z) (Strip.positive Z).le
  nlinarith only [norm_nonneg (hessianArray H),h₁,h₂,sq_nonneg (Strip.maximum O α i 1 x),
    mul_nonneg hd (add_nonneg (norm_nonneg (hessianArray H)) h₁)]

end Curvature.Graph.CoefficientFormula
