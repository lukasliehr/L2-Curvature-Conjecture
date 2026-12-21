import Curvature.Graph.Heights.Translation.Input
import Curvature.Graph.Heights.Translation.Limit

/-!
# The translated increment in the chart norm of a height

Keep the common restriction estimate separate from the local
continuity result. It is the only bound needed for the perturbation
of the input itself.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_add repLinear)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {h x : X}

set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

def localSize (h : X) (u : D.core.XSpace δ) :=
  P.changeSize (P.localValue D hd d u) (P.localHess D hd d u) h

theorem localSize_uniform :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ h, P.small h → ‖h‖ ≤ 1 → ∀ u : D.core.XSpace δ,
      P.localSize D hd d h u ≤ C * ‖u‖ₑ := by
  obtain ⟨C,hC,hb⟩ := P.restriction D hd d
  refine ⟨P.changeCost * C,ENNReal.mul_lt_top P.changeCost_finite hC,fun h hh hn u => ?_⟩
  obtain ⟨hv,hs,hH⟩ := P.local_input D hd d u
  rw [mul_assoc]
  exact (P.changeSize_bound (P.classical D hd d u) hv hs hH hh hn).trans
    (mul_le_mul_right (hb u) _)

theorem localSize_limit (u : D.core.XSpace δ) :
    Tendsto (fun h => P.localSize D hd d h u) (𝓝 0) (𝓝 0) := by
  obtain ⟨hv,hs,hH⟩ := P.local_input D hd d u
  exact P.changeSize_tendsto (P.classical D hd d u) hv hs hH

theorem local_weak (hh : P.small h) (u : D.core.XSpace δ) :
    let f := P.localValue D hd d u
    let H := P.localHess D hd d u
    WeakTwo P.O 4 (P.increment h f) (fderiv ℝ (P.increment h f))
      (P.movedSecond h (fderiv ℝ f) H - H) :=
  P.increment_weak hh (P.classical D hd d u) (P.weak_two D hd d u)

end Curvature.Graph.Heights.Ball
